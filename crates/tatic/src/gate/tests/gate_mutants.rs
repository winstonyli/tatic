//! Goal 4's S2c mutant set: mutated bodies of the covered terms are `Rejected` at a named layer, and where the mutant
//! has a statement of its own the kernel refuses the positive case's proof against it (a forged proof).

use tatic_kernel::scoped;
use tatic_wasm::encoding::holds;
use tatic_wasm::machine::{Class, Entry, Ins, Table};

use super::baseline::census;
use super::gate::{big, compiled, the_five};
use crate::jit::compile::{compile_specialised, CompiledFragment};
use crate::lang::term::{Hash, TermStore};
use crate::gate::{build, gate, Layer, Verdict};
use crate::support::samples::{capturing_closure_loop, factorial, fib, non_tail_closure_carrying_recursion, source, straight_line, twice};
use crate::testing::ins_mutate::{arities, body_pos, count_call_sites, edit_call_site, mutate, with_entry, with_record};
use Layer::{Shape, Walk};

type Build = Box<dyn Fn(&mut TermStore) -> Hash>;
/// The term the gate sees, its hash and its compiled fragment, built afresh at each call.
pub(super) type Subject<'a> = &'a dyn Fn() -> (TermStore, Hash, CompiledFragment);
type Edit = Box<dyn Fn(&Ins) -> Option<Ins>>;

pub(super) fn clip(s: String) -> String {
    s.chars().take(300).collect()
}

/// `v` is `Rejected` at `layer`.
pub(super) fn rejected_by(v: Verdict, layer: Layer, what: &str) {
    match &v {
        Verdict::Rejected(l, why) if *l == layer => println!("{what}: {l:?}: {}", clip(why.clone())),
        other => panic!("{what}: wanted Rejected({layer:?}), got {}", clip(format!("{other:?}"))),
    }
}

/// The positive case's proof does not prove the mutant's statement. Only for a mutant `build` gives a statement of its
/// own: a mutant `build` refuses has nothing to forge against and is asserted with `rejected_by(.., Layer::Shape, ..)`.
pub(super) fn forged_rejected(table: &Table, pos: (&TermStore, Hash, &CompiledFragment), mutant: (&TermStore, Hash, &CompiledFragment)) {
    scoped(|| {
        let (stmt, proof) = build(table, pos.0, pos.1, pos.2).expect("the positive case builds");
        let proof = proof.expect("the generator proves the positive case");
        let (mutant_stmt, _) = build(table, mutant.0, mutant.1, mutant.2).unwrap_or_else(|v| panic!("build refused the mutant: {v:?}"));
        assert!(stmt != mutant_stmt, "the mutant's statement should differ from the positive case's");
        assert!(holds(&proof, &mutant_stmt).is_err(), "the positive proof was accepted against the mutant's statement");
    })
}

/// One mutant of the body of the subject's term (the record `body_pos` names): `Rejected` at `layer` by the gate, and
/// forged-rejected where `build` gives it a statement (a mutant `build` refuses must be a shape rejection).
fn check(label: &str, subject: Subject, code: Vec<Ins>, layer: Layer) {
    let frag = subject().2;
    let p = body_pos(&frag);
    check_frag(label, subject, with_record(frag, p, |e| Entry { code, ..e }), layer)
}

/// `check` for a mutant module (any record or source edited), given whole. A mutant `build` refuses at the shape or
/// pairing check has no statement to forge against.
pub(super) fn check_frag(label: &str, subject: Subject, mutant: CompiledFragment, layer: Layer) {
    let (s, h, frag) = subject();
    let label = label.to_string();
    big(move || {
        let table = tatic_wasm::wasm::table();
        rejected_by(gate(table, &s, h, &mutant), layer, &label);
        match scoped(|| build(table, &s, h, &mutant).map(|_| ())) {
            Ok(()) => forged_rejected(table, (&s, h, &frag), (&s, h, &mutant)),
            Err(Verdict::Rejected(l @ (Shape | Layer::Pairing), _)) => assert_eq!(layer, l, "{label}"),
            Err(other) => panic!("{label}: build refused with {}", clip(format!("{other:?}"))),
        }
    })
}

/// Goal 1's five terms and factorial (spec S2c "Done when").
fn the_six() -> Vec<(&'static str, Build)> {
    let mut v: Vec<(&'static str, Build)> = the_five().into_iter().map(|(n, b, _)| (n, b)).collect();
    v.push(("factorial", Box::new(factorial)));
    v
}

/// The code of the record `body_pos` names.
fn body_code(frag: &CompiledFragment) -> Vec<Ins> {
    frag.records()[body_pos(frag)].expect("the body's record").code.clone()
}

fn code_of(subject: Subject) -> Vec<Ins> {
    body_code(&subject().2)
}

#[test]
fn gate_rejects_mutations() {
    type Mutation = (&'static str, Edit, &'static [(&'static str, Layer)]);
    let mutations: Vec<Mutation> = vec![
        ("swap if arms", Box::new(|i| match i { Ins::If(t, e) => Some(Ins::If(e.clone(), t.clone())), _ => None }), &[("straight_line", Walk), ("factorial", Walk)]),
        ("lt -> lt_u", Box::new(|i| (i == &Ins::row("lt")).then_some(Ins::row("lt_u"))), &[("straight_line", Walk)]),
        (
            "add -> sub",
            Box::new(|i| (i == &Ins::row("add")).then_some(Ins::row("sub"))),
            &[("inc", Walk), ("doubling_4", Walk), ("straight_line", Walk), ("a_capturing_closure_call", Walk), ("a_pap_capturing", Walk)],
        ),
        ("mul -> add", Box::new(|i| (i == &Ins::row("mul")).then_some(Ins::row("add"))), &[("straight_line", Walk), ("factorial", Walk)]),
        (
            "const v -> const v + 1",
            Box::new(|i| match i {
                Ins::Row { name: "const", operand } => Some(Ins::konst(operand.wrapping_add(1))),
                _ => None,
            }),
            &[("inc", Walk), ("straight_line", Walk), ("a_capturing_closure_call", Walk), ("a_pap_capturing", Walk), ("factorial", Walk)],
        ),
        // a slot past the function's own width is a scratch slot since step 2 (its read before any write is the walk's
        // to refuse, not the shape check's); on the two-parameter term it is another slot
        (
            "local.get 0 -> 1",
            Box::new(|i| (i == &Ins::get(0)).then_some(Ins::get(1))),
            &[("inc", Walk), ("doubling_4", Walk), ("straight_line", Walk), ("a_capturing_closure_call", Walk), ("a_pap_capturing", Walk), ("factorial", Walk)],
        ),
        ("local.get 1 -> 0", Box::new(|i| (i == &Ins::get(1)).then_some(Ins::get(0))), &[("straight_line", Walk)]),
    ];
    for (name, b) in the_six() {
        let subject = || compiled(&*b);
        let code = code_of(&subject);
        let (s, h, frag) = subject();
        assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted, "{name}: the unmutated body should pass");
        for (what, f, applies) in &mutations {
            let mutated = mutate(&code, &**f);
            let layer = applies.iter().find(|(n, _)| *n == name).map(|(_, l)| *l);
            assert_eq!(mutated != code, layer.is_some(), "{name}: '{what}' {} the body", if layer.is_some() { "did not change" } else { "changed" });
            if let Some(layer) = layer {
                check(&format!("{name}: {what}"), &subject, mutated, layer);
            }
        }
        check(&format!("{name}: an unknown row"), &subject, [code.as_slice(), &[Ins::row("nop")]].concat(), Shape);
    }
}


/// `code` with the first instruction `f` maps replaced inside the last top-level `If`'s then arm (the base case).
fn in_then_arm(code: &[Ins], f: &dyn Fn(&Ins) -> Option<Ins>) -> Vec<Ins> {
    let mut out = code.to_vec();
    let Some(Ins::If(t, _)) = out.iter_mut().rev().find(|i| matches!(i, Ins::If(..))) else { panic!("no If in {code:?}") };
    *t = mutate(t, f);
    out
}

/// A term built from source text.
fn src(text: &'static str) -> Build {
    Box::new(move |s: &mut TermStore| source(s, text))
}

const SUM: &str = "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (add acc n))))";

/// An edit of one call site: the block, the call's index and the argument ranges; false when it does not apply.
pub(super) type SiteEdit<'a> = &'a dyn Fn(&mut Vec<Ins>, usize, &[std::ops::Range<usize>]) -> bool;

/// Each site of the body's self call (`Call(p)`, `p` its `body_pos`) in the subject's body edited by `edit` (where it
/// applies) is `Rejected` at `layer`; returns how many sites it applied to.
fn at_each_site(name: &str, what: &str, subject: Subject, layer: Layer, edit: SiteEdit) -> usize {
    let (_, _, frag) = subject();
    let (p, code, arities) = (body_pos(&frag), body_code(&frag), arities(&frag));
    let mut applied = 0;
    for site in 0..count_call_sites(&code, p) {
        let changed = std::cell::Cell::new(false);
        let mutated = edit_call_site(&code, site, p, &arities, tatic_wasm::wasm::table(), &|b, i, args| changed.set(edit(b, i, args)));
        if changed.get() {
            assert_ne!(mutated, code, "{name}: '{what}' at site {site} did not change the body");
            check(&format!("{name}: {what} (site {site})"), subject, mutated, layer);
            applied += 1;
        }
    }
    applied
}

/// A `local.get` index changed in the site's arguments: slot `i` read as slot `(i + 1) % 2`.
fn arg_local_get_changed(b: &mut Vec<Ins>, _call: usize, args: &[std::ops::Range<usize>]) -> bool {
    let Some(at) = args.iter().flat_map(|r| r.clone()).find(|j| matches!(&b[*j], Ins::Row { name: "local.get", .. })) else { return false };
    let Ins::Row { operand, .. } = &b[at] else { unreachable!() };
    b[at] = Ins::get((operand + 1) % 2);
    true
}

pub(super) fn args_swapped(b: &mut Vec<Ins>, _call: usize, args: &[std::ops::Range<usize>]) -> bool {
    let [first, second, ..] = args else { return false };
    let (x, y) = (b[first.clone()].to_vec(), b[second.clone()].to_vec());
    assert_eq!(first.end, second.start, "adjacent arguments");
    b.splice(first.start..second.end, y.into_iter().chain(x));
    true
}

pub(super) fn arg_instruction_dropped(b: &mut Vec<Ins>, _call: usize, args: &[std::ops::Range<usize>]) -> bool {
    b.remove(args.last().expect("an argument").end - 1);
    true
}

pub(super) fn arg_instruction_added(b: &mut Vec<Ins>, call: usize, _args: &[std::ops::Range<usize>]) -> bool {
    b.insert(call, Ins::konst(0));
    true
}

fn call_dropped(b: &mut Vec<Ins>, call: usize, _args: &[std::ops::Range<usize>]) -> bool {
    b.remove(call);
    true
}

/// `b` compiled and mapped back to the `Call` form (`loop_form::call_form_frag`): the lowering emits a tail self call
/// as the loop form, and these mutators edit `Call` sites.
fn call_formed(b: &Build) -> (TermStore, Hash, CompiledFragment) {
    let (s, h, f) = compiled(&**b);
    (s, h, super::loop_form::call_form_frag(f))
}

#[test]
fn self_call_site_mutants_are_rejected() {
    let terms: [(&str, Build, usize); 3] =
        [("factorial", Box::new(factorial), 1), ("fib", Box::new(fib), 1), ("capturing_closure_loop", Box::new(capturing_closure_loop), 2)];
    let mut applied = std::collections::BTreeMap::<&str, usize>::new();
    for (name, b, arity) in &terms {
        let subject = || call_formed(b);
        let mut run = |what: &'static str, layer: Layer, edit: SiteEdit| {
            *applied.entry(what).or_default() += at_each_site(name, what, &subject, layer, edit);
        };
        // slot 1 is past a one-parameter function's frame: a scratch slot (the walk refuses its stale read); on two
        // parameters it is another slot
        run("an argument's local.get index changed", Walk, &arg_local_get_changed);
        run("two arguments swapped", Walk, &args_swapped);
        // no statement exists for these two: the shape check refuses the stack they leave
        run("an argument instruction dropped", Shape, &arg_instruction_dropped);
        run("an argument instruction added", Shape, &arg_instruction_added);
        // two words left standing is a shape error; one word is a well-formed stack that parts from the source
        run("the Call dropped", if *arity == 2 { Shape } else { Walk }, &call_dropped);
    }
    // every mutator applied (the swap only at the two-parameter loop's one site; the others at the four sites)
    assert_eq!(applied["two arguments swapped"], 1);
    for k in ["an argument's local.get index changed", "an argument instruction dropped", "an argument instruction added", "the Call dropped"] {
        assert_eq!(applied[k], 4, "{k}");
    }
}

#[test]
fn an_if_arm_swap_is_rejected() {
    for (name, b) in [("straight_line", Box::new(straight_line) as Build), ("factorial", Box::new(factorial))] {
        let subject = || compiled(&*b);
        let swapped = mutate(&code_of(&subject), &|i| match i {
            Ins::If(t, e) => Some(Ins::If(e.clone(), t.clone())),
            _ => None,
        });
        check(&format!("{name}: if arms swapped"), &subject, swapped, Walk);
    }
}

/// The no-loop spike's control list (doc 15, "Tail self-calls as `return_call`, with no `loop` or `br`: a spike"), minus
/// its `return_call`-for-`call` mutant: the records carry `Call` only and the printer now prints `call` alone (no
/// `return_call` form exists), so there is no such mutant here. The subject is mapped back to the `Call` form
/// (`call_formed`); the shipped loop form's mutants are in `loop_form.rs`.
#[test]
fn no_loop_spike_controls_are_rejected() {
    let terms: [(&str, Build, usize); 3] = [("sum loop", src(SUM), 2), ("factorial", Box::new(factorial), 1), ("fib", Box::new(fib), 1)];
    for (name, b, arity) in &terms {
        let subject = || call_formed(b);
        let code = code_of(&subject);
        let holds_row = |r: &str| format!("{code:?}").contains(&format!("name: \"{r}\""));
        let mut seen = 0;
        let mut ctl = |what: &str, mutated: Vec<Ins>, layer: Layer| {
            assert_ne!(mutated, code, "{name}: '{what}' did not change the body");
            check(&format!("{name}: {what}"), &subject, mutated, layer);
            seen += 1;
        };
        // operator swaps, and `<=` / `<` exchanged
        for (from, to) in [("add", "sub"), ("sub", "add"), ("mul", "add"), ("le", "lt"), ("lt", "le")] {
            if holds_row(from) {
                ctl(&format!("{from} -> {to}"), mutate(&code, &|i| (i == &Ins::row(from)).then_some(Ins::row(to))), Walk);
            }
        }
        ctl("branches swapped", mutate(&code, &|i| match i { Ins::If(t, e) => Some(Ins::If(e.clone(), t.clone())), _ => None }), Walk);
        // a wrong local.get in the condition (the code before the If)
        let cond_end = code.iter().position(|i| matches!(i, Ins::If(..))).unwrap();
        let at = (0..cond_end).find(|j| matches!(&code[*j], Ins::Row { name: "local.get", .. })).unwrap();
        let mut wrong_cond = code.clone();
        wrong_cond[at] = Ins::get(1);
        ctl("a wrong local.get in the condition", wrong_cond, Walk);
        // a wrong base case
        let wrong_base = in_then_arm(&code, &|i| match i {
            Ins::Row { name: "const", operand } => Some(Ins::konst(operand + 1)),
            Ins::Row { name: "local.get", .. } => Some(Ins::konst(0)),
            _ => None,
        });
        ctl("a wrong base case", wrong_base, Walk);
        assert!(seen >= 5, "{name}: only {seen} controls applied");
        // a call's constants off by one and by two (the first constant in a site's arguments), a wrong local.get in an
        // argument, and the call dropped
        for by in [1, 2] {
            let off = |b: &mut Vec<Ins>, _: usize, args: &[std::ops::Range<usize>]| {
                let Some(at) = args.iter().flat_map(|r| r.clone()).find(|j| matches!(&b[*j], Ins::Row { name: "const", .. })) else { return false };
                let Ins::Row { operand, .. } = &b[at] else { unreachable!() };
                b[at] = Ins::konst(operand + by);
                true
            };
            assert!(at_each_site(name, &format!("a call constant off by {by}"), &subject, Walk, &off) >= 1, "{name}: no call constant to move");
        }
        assert!(at_each_site(name, "a wrong local.get in a call argument", &subject, Walk, &arg_local_get_changed) >= 1);
        let dropped = if *arity == 2 { Shape } else { Walk };
        assert!(at_each_site(name, "the call dropped", &subject, dropped, &call_dropped) >= 1);
    }
}

/// The census term `i` as the gate sees it; `None` when it does not compile.
fn census_subject(i: usize) -> Option<(TermStore, Hash, CompiledFragment)> {
    let (_, s, h) = census().swap_remove(i);
    let c = compile_specialised(&s, h, crate::jit::shape::peel(&s, h).map_or(0, |p| p.0))?;
    Some((c.term.0, c.term.1, c.frag))
}

/// For each Word row `r` of the wasm table that has a source operator (not `shl`, `shr_u`, `or`), plus `lt_u`: `r` replaced by another row of its group (the comparisons, or the rest) in a covered term that
/// holds it is `Rejected`, forged too. The carriers are pinned census terms (checked here to hold `r` and be `Accepted`),
/// not "the first covered term that holds `r`": that rule picks `redundant_arithmetic_recursion` for `add`, whose
/// `x + 0` swapped to `x - 0` is the same function, which the gate neither accepts nor refuses within minutes (PARKED.md,
/// "the gate's time on an equivalent operator swap"). `lt_u` has no source operator, so its mutant is the code-level swap
/// `lt` to `lt_u` on `straight_line` (as v0.7 does), and no covered census term holds `eq` or `div`, so each takes a term
/// local to this test (`eq` swapped to `lt`, `div` to the next Word row).
#[test]
fn every_row_has_an_operator_swap_mutant() {
    let t = tatic_wasm::wasm::table();
    // `shl`, `shr_u` and `or` have no `PrimOp`, so no census term holds them and `carrier` cannot build a mutant; the swap
    // target is the next row among the carried ones, so each swap pair stays what it was before they joined the table
    let uncarried = ["shl", "shr_u", "or"];
    for r in uncarried {
        assert_eq!(t.row(r).map(|row| row.class), Some(Class::Word), "{r} is a Word row");
        assert!(crate::lang::term::PrimOp::ALL.iter().all(|p| p.name() != r), "{r} has a PrimOp now: give it a carrier");
    }
    let rows: Vec<&str> =
        t.names().into_iter().filter(|n| matches!(t.row(n).unwrap().class, Class::Word) && !uncarried.contains(n)).collect();
    assert_eq!(rows, ["add", "sub", "mul", "div", "mod", "lt", "le", "eq", "lt_u"], "no row built before is skipped");
    // comparisons are Word rows too: the swap pairs stay within the comparisons and within the rest, by name
    let is_cmp = |n: &str| matches!(n, "lt" | "le" | "eq" | "lt_u");
    let next = |r: &str| {
        let same: Vec<&str> = rows.iter().copied().filter(|n| is_cmp(n) == is_cmp(r)).collect();
        same[(same.iter().position(|n| *n == r).unwrap() + 1) % same.len()]
    };
    let carrier = |r: &str| -> Option<&'static str> {
        match r {
            "add" | "lt" => Some("fib"),
            "sub" | "mul" | "le" => Some("factorial"),
            "mod" => Some("gcd"),
            _ => None,
        }
    };
    let local: Build = src("(lam (a b) (if (eq a b) a b))");
    let straight: Build = Box::new(straight_line);
    for r in &rows {
        let (to, from) = (next(r), *r);
        match (carrier(r), *r) {
            (_, "lt_u") => {
                let subject = || compiled(&*straight);
                let mutated = mutate(&code_of(&subject), &|i| (i == &Ins::row("lt")).then_some(Ins::row("lt_u")));
                check("straight_line: lt -> lt_u", &subject, mutated, Walk);
            }
            (Some(name), _) => {
                let i = census().iter().position(|(n, ..)| *n == name).expect("a census term");
                let subject = || census_subject(i).unwrap();
                let code = code_of(&subject);
                assert!(format!("{code:?}").contains(&format!("name: \"{from}\"")), "{name} holds {from}");
                let (s, h, frag) = subject();
                assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted, "{name} is covered");
                let mutated = mutate(&code, &|ins| (ins == &Ins::row(from)).then_some(Ins::row(to)));
                check(&format!("{name}: {from} -> {to}"), &subject, mutated, Walk);
            }
            (None, "div") => {
                let quotient: Build = src("(lam (a b) (div a b))");
                let subject = || compiled(&*quotient);
                let mutated = mutate(&code_of(&subject), &|ins| (ins == &Ins::row("div")).then_some(Ins::row(to)));
                check(&format!("a / b term: div -> {to}"), &subject, mutated, Walk);
            }
            (None, "eq") => {
                let subject = || compiled(&*local);
                let mutated = mutate(&code_of(&subject), &|ins| (ins == &Ins::row("eq")).then_some(Ins::row("lt")));
                check("a == b term: eq -> lt", &subject, mutated, Walk);
            }
            (None, other) => panic!("no carrier for the row {other}"),
        }
    }
}

#[test]
fn real_term_controls_are_rejected() {
    for (name, b, from, to) in [("factorial", Box::new(factorial) as Build, "mul", "add"), ("fib", Box::new(fib), "add", "sub")] {
        let subject = || compiled(&*b);
        let mutated = mutate(&code_of(&subject), &|i| (i == &Ins::row(from)).then_some(Ins::row(to)));
        check(&format!("{name}: {from} -> {to}"), &subject, mutated, Walk);
    }
}

/// The kernel negative for a self-call term: factorial's proof is not a proof of fib's statement.
#[test]
fn factorials_proof_does_not_prove_fibs_statement() {
    let ((sf, hf, ff), (sb, hb, fb)) = (compiled(&factorial), compiled(&fib));
    big(move || {
        scoped(|| {
            let table = tatic_wasm::wasm::table();
            let (_, proof) = build(table, &sf, hf, &ff).expect("factorial builds");
            let (fib_stmt, _) = build(table, &sb, hb, &fb).expect("fib builds");
            assert!(holds(&proof.expect("factorial's proof"), &fib_stmt).is_err());
        })
    });
}

/// `code` with `code[at..at + expect.len()]` (which must be `expect`) replaced by `with`.
fn splice_at(code: &[Ins], at: usize, expect: &[Ins], with: &[Ins]) -> Vec<Ins> {
    assert_eq!(&code[at..at + expect.len()], expect, "the edit's site moved: {code:?}");
    [&code[..at], with, &code[at + expect.len()..]].concat()
}

/// `code`'s last top-level `If`, its else arm rewritten by `f`.
fn in_else(code: &[Ins], f: impl FnOnce(&[Ins]) -> Vec<Ins>) -> Vec<Ins> {
    let (head, last) = code.split_at(code.len() - 1);
    let Ins::If(t, e) = &last[0] else { panic!("the last instruction is not an If: {code:?}") };
    [head, &[Ins::If(t.clone(), f(e))]].concat()
}

/// Mutants of the closure convention on `non_tail_closure_carrying_recursion` (entry `$c2`, the recursion `$c0`, the
/// closure `$c1`; the entry packs the closure word as `const 0; konst 32; shl; konst 1; or`).
#[test]
fn closure_convention_mutants_are_rejected_on_the_carrying_recursion() {
    let subject = || compiled(&non_tail_closure_carrying_recursion);
    let (_, _, frag) = subject();
    let entry = frag.entry().code.clone();
    assert_eq!(frag.entry_pos, 2);
    let (pack, or, tail) = ([Ins::konst(0), Ins::konst(32), Ins::row("shl"), Ins::konst(1)], Ins::row("or"), 4);

    // index off by one: the `konst 1` before `or` (entry position 4) becomes `konst 2`
    assert_eq!(entry[tail + 1], or);
    check("index off by one", &subject, splice_at(&entry, tail, &[Ins::konst(1)], &[Ins::konst(2)]), Walk);

    // halves swapped: positions 1 and 4 exchanged (`konst 1` first as the environment half, `const 0` the index)
    assert_eq!(&entry[1..5], &pack);
    let swapped = splice_at(&entry, 1, &pack, &[Ins::konst(1), Ins::konst(32), Ins::row("shl"), Ins::konst(0)]);
    check("halves swapped", &subject, swapped, Walk);

    // closure body: `$c1`'s `konst 1` (position 1 of its code) becomes `konst 2`
    let c1 = with_record(subject().2, 1, |e| Entry { code: splice_at(&e.code, 1, &[Ins::konst(1)], &[Ins::konst(2)]), ..e });
    check_frag("closure body changed", &subject, c1, Walk);

    // argument replaced: in `$c0`'s else arm the closure call's argument, position 11, `get 2` becomes `get 0`
    let c0 = with_record(subject().2, 0, |e| Entry { code: in_else(&e.code, |a| splice_at(a, 11, &[Ins::get(2)], &[Ins::get(0)])), ..e });
    check_frag("argument replaced", &subject, c0, Walk);

    // closure call dropped: in `$c0`'s else arm positions 12..15, `get 3; wrap; call_indirect $t0` (the held head, slot 3),
    // become `add`
    let drop = [Ins::get(3), Ins::row("wrap"), Ins::CallIndirect(0)];
    let c0 = with_record(subject().2, 0, |e| Entry { code: in_else(&e.code, |a| splice_at(a, 12, &drop, &[Ins::row("add")])), ..e });
    check_frag("closure call dropped", &subject, c0, Layer::Pairing);
}

/// `twice` (`\f x. f (f x)`) with one of its two closure calls gone: the inner call's `get 3; wrap; call_indirect $t0`
/// (the held head, slot 3; entry positions 13..16) becomes `add`, folding the inner call's environment half and argument into one word.
#[test]
fn a_twice_with_one_closure_call_is_rejected() {
    let subject = || compiled(&twice);
    let entry = subject().2.entry().code.clone();
    let inner = [Ins::get(3), Ins::row("wrap"), Ins::CallIndirect(0)];
    let mutant = with_entry(subject().2, |e| Entry { code: splice_at(&entry, 13, &inner, &[Ins::row("add")]), ..e });
    // the entry's code makes one closure call where the term's reading draws two classes for it: `build` refuses the
    // mutant at `Pairing`, so there is no statement to forge the positive proof against (`check_frag` takes the refusal)
    check_frag("one closure call of two", &subject, mutant, Layer::Pairing);
}

/// What the empty set leaves unobserved, pinned: `twice`'s inner closure call's argument (`get 1`, at 12) read as
/// `get 0` is `Accepted`, because on the empty set the inner call answers `z` whatever it is given, on both sides. So
/// `twice`'s `Accepted` says only that each closure call traps.
#[test]
fn an_argument_into_an_empty_set_is_unobserved() {
    let entry = compiled(&twice).2.entry().code.clone();
    let mutant = with_entry(compiled(&twice).2, |e| Entry { code: splice_at(&entry, 12, &[Ins::get(1)], &[Ins::get(0)]), ..e });
    let (s, h, _) = compiled(&twice);
    big(move || assert_eq!(gate(tatic_wasm::wasm::table(), &s, h, &mutant), Verdict::Accepted));
}

/// Step 1's convention mutants (spec D1): on `oversized`'s `Direct` closure `$c0` (capture in slot 0, argument in 1) and
/// on factorial in the `Pointer` layout (env word in slot 0), each `Rejected` and never `NotCovered`.
#[test]
fn step1_capture_mutants_are_rejected() {
    use tatic_wasm::machine::EnvAccess;
    // a `Direct` capture read one slot off: `$c0`'s `get 0` (the capture) reads the argument
    let over = || compiled(&crate::testing::test_corpus::oversized_source_with_a_shrinking_step);
    let c0 = over().2.records()[1].expect("$c0").code.clone();
    assert_eq!(c0, [Ins::get(0)], "{c0:?}");
    let off = with_record(over().2, 1, |e| Entry { code: vec![Ins::get(1)], ..e });
    check_frag("a Direct capture read one slot off", &over, off, Walk);

    // the env word in the wrong slot: factorial's self call pushes `get 1` (the parameter) where `get 0` is the env word;
    // the `Pointer` record is the loop's, which the entry calls (the entry no longer forwards, so not through `check`)
    let fact = || super::capturing::pointer_called_directly(&factorial);
    let p = fact().2.records().iter().position(|r| r.is_some_and(|e| e.env == EnvAccess::Pointer)).expect("a Pointer record");
    let code = fact().2.records()[p].expect("the loop's record").code.clone();
    let wrong = edit_call_site(&code, 0, p, &arities(&fact().2), tatic_wasm::wasm::table(), &|b, _i, args| b[args[0].start] = Ins::get(1));
    check_frag("the env word in the wrong slot", &fact, with_record(fact().2, p, |e| Entry { code: wrong, ..e }), Walk);

    // a `CallIndirect` naming a table past the list: the carrying recursion's closure call through table 1 of one
    let carry = || compiled(&non_tail_closure_carrying_recursion);
    let short = super::gate::rewrite_code(carry().2, &|code| code.iter_mut().for_each(|i| if *i == Ins::CallIndirect(0) { *i = Ins::CallIndirect(1) }));
    check_frag("a CallIndirect past the table list", &carry, short, Shape);
}

/// Step 4's mutant (spec Checks): the env word (`i32.const 0; i32.wrap_i64`) dropped from the direct call into a
/// `Pointer` record, leaving the call one operand short.
#[test]
fn step4_dropped_env_word_is_rejected() {
    use super::capturing::pointer_called_directly;
    let subject = || pointer_called_directly(&crate::testing::test_corpus::let_bound_factorial_10);
    let frag = subject().2;
    let at = frag.entry().code.clone();
    let dropped = edit_call_site(&at, 0, 0, &arities(&frag), tatic_wasm::wasm::table(), &|b, _i, args| {
        b.drain(args[0].start..args[0].start + 2);
    });
    assert_ne!(dropped, at);
    check_frag("the env word dropped from a direct call into a Pointer record", &subject, with_entry(frag, |e| Entry { code: dropped, ..e }), Shape);
}

/// Mutants of a `rec` closure value (decision q1): the entry of `gate/tests/capturing.rs#a_capturing_pointer_loop_built_as_a_rec_closure_value_is_accepted`
/// packs `g`'s word as `.. local.get 0; store; local.get 2; const 32; shl; const 1; or`. Storing the other parameter as
/// the capture, dropping the shift, or naming another position each part from the source.
#[test]
fn rec_closure_value_mutants_are_rejected() {
    let subject = || super::gate::uncompiled("(lam (k n) ((rec f (i h) (if (le i 0) (h n 0) (f (sub i 1) h))) 1 (rec g (m acc) (if (le m 0) acc (g (sub m 1) (add acc k))))))");
    let code = subject().2.entry().code.clone();
    let store = [Ins::get(0), Ins::row("store")];
    let pack = [Ins::get(2), Ins::konst(32), Ins::row("shl"), Ins::konst(1), Ins::row("or")];
    for (label, mutant) in [
        ("the other parameter stored as the rec closure's capture", splice_at(&code, 8, &store, &[Ins::get(1), Ins::row("store")])),
        ("the rec closure word's shift dropped", splice_at(&code, 10, &pack, &[Ins::get(2), Ins::konst(1), Ins::row("or")])),
        ("the rec closure word naming another position", splice_at(&code, 10, &pack, &[Ins::get(2), Ins::konst(32), Ins::row("shl"), Ins::konst(0), Ins::row("or")])),
    ] {
        check(label, &subject, mutant, Walk);
    }
}

/// `code` with every row `name` whose operand is `from` (at any depth) given the operand `to`.
pub(super) fn retarget(code: &[Ins], name: &'static str, from: i64, to: i64) -> Vec<Ins> {
    code.iter()
        .map(|i| match i {
            Ins::Row { name: n, operand } if *n == name && *operand == from => Ins::at(name, to),
            Ins::If(t, e) => Ins::If(retarget(t, name, from, to), retarget(e, name, from, to)),
            other => other.clone(),
        })
        .collect()
}

/// Step 2's scratch mutants (spec D2, D6), each `Rejected` by the walk: a scratch slot read before its write in a loop
/// (the head's slot written to the next one), the closure call dispatching on another word than the head it shifted, and
/// a scratch slot colliding with a parameter.
#[test]
fn step2_scratch_mutants_are_rejected() {
    // a loop whose closure call holds its head in a scratch slot
    let looped = || super::gate::unspecialised(&crate::support::samples::tail_recursive_loop_with_if_between_closures_self_call_arg);
    let (_, _, frag) = looped();
    let recs = frag.records();
    let (pos, e) = recs
        .iter()
        .enumerate()
        .find_map(|(p, r)| {
            let e = (*r)?;
            let (mut br, mut scratch) = (false, false);
            tatic_wasm::machine::visit_ins(&e.code, &mut |i| match i {
                Ins::Br => br = true,
                Ins::Row { name: "local.set", operand } if *operand as usize >= e.width => scratch = true,
                _ => {}
            });
            (br && scratch).then(|| (p, e.clone()))
        })
        .expect("a record with a restart and a scratch slot");
    let slot = e.locals(tatic_wasm::wasm::table()) as i64 - 1;
    let unwritten = with_record(looped().2, pos, |e| Entry { code: retarget(&e.code, "local.set", slot, slot + 1), ..e });
    check_frag("a scratch slot read before its write in a loop", &looped, unwritten, Walk);

    // the carrying recursion's `$c0` holds its head in slot 3 (width 3)
    let carry = || compiled(&non_tail_closure_carrying_recursion);
    // the head lowered twice against a source that reads it once, on `over_application_if_between_closures`, whose head
    // `10 |> 3 |> c0` allocates a closure and is held in slot 0 (Accepted unmutated, so the verdict is the mutant's own): `set 0; get 0; shr;
    // wrap; 100; get 0; wrap` becomes the head's node at both reads. (A head that is a bare `local.get` is no mutant:
    // reading a parameter twice is the same word, and the gate rightly accepts it.)
    let held_head = || super::gate::unspecialised(&crate::support::samples::over_application_if_between_closures);
    let head = [Ins::konst(10), Ins::konst(3), Ins::Call(0)];
    let held = [Ins::set(0), Ins::get(0), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(100), Ins::get(0), Ins::row("wrap"), Ins::CallIndirect(0)];
    let twice_head = [Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(100), Ins::konst(10), Ins::konst(3), Ins::Call(0), Ins::row("wrap"), Ins::CallIndirect(0)];
    let entry = held_head().2.entry().code.clone();
    assert_eq!(&entry[..3], &head, "{entry:?}");
    let twice = || with_entry(held_head().2, |e| Entry { code: splice_at(&entry, 3, &held, &twice_head), ..e });
    // measured: the source reads the head once, so the walk meets a second call where it expects the branch (`Walk`)
    let (s, h, base) = held_head();
    let mutant = twice();
    let (unmutated, mutated) = super::gate::big(move || (gate(tatic_wasm::wasm::table(), &s, h, &base), gate(tatic_wasm::wasm::table(), &s, h, &mutant)));
    assert_eq!(unmutated, Verdict::Accepted, "the unmutated module is the baseline");
    assert_eq!(
        mutated,
        Verdict::Rejected(Walk, "body/after/then: the machine calls a function but the source branches (or another function, or another arity)".into()),
        "head lowered twice"
    );
    check_frag("the head lowered twice", &held_head, twice(), Walk);
    // (the dispatch's read, `get 3` at 12 of the else arm, reads parameter 0 instead)
    let other_word = with_record(carry().2, 0, |e| Entry { code: in_else(&e.code, |a| splice_at(a, 12, &[Ins::get(3)], &[Ins::get(0)])), ..e });
    check_frag("the call dispatching on another word than the head it shifted", &carry, other_word, Walk);
    let collides = with_record(carry().2, 0, |e| Entry { code: retarget(&retarget(&e.code, "local.set", 3, 2), "local.get", 3, 2), ..e });
    check_frag("a scratch slot colliding with a parameter", &carry, collides, Walk);
}

/// Step 3's memory mutants (spec D3, D4), on `over_application_if_between_closures` (a callee whose two arms each build
/// a closure of its two captures): each `Rejected`, never `NotCovered`. A wrong store or load offset, a dropped store,
/// another capture's value stored, an allocation too small and the pack's shift changed part the code from the source's
/// term; an `alloc` with an operand is the derived operand rule's refusal.
#[test]
fn step3_memory_mutants_are_rejected() {
    use crate::support::samples::over_application_if_between_closures;
    let subject = || super::gate::unspecialised(&over_application_if_between_closures);
    let holds = |e: &Entry, r: &dyn Fn(&Ins) -> bool| {
        let mut found = false;
        tatic_wasm::machine::visit_ins(&e.code, &mut |i| found |= r(i));
        found
    };
    let mem_row = |name: &'static str| move |i: &Ins| matches!(i, Ins::Row { name: n, .. } if *n == name);
    let store = |k: i64| Ins::at("store", k);
    let record_with = |r: &dyn Fn(&Ins) -> bool| subject().2.records().iter().position(|e| e.is_some_and(|e| holds(e, r))).expect("a record holds the row");
    let mutant = |at: &dyn Fn(&Ins) -> bool, f: &dyn Fn(&Ins) -> Option<Ins>| {
        let pos = record_with(at);
        with_record(subject().2, pos, |e| Entry { code: mutate(&e.code, f), ..e })
    };
    let mut seen = 0;
    let mut run = |label: &str, m: CompiledFragment, layer: Layer| {
        seen += 1;
        check_frag(label, &subject, m, layer)
    };
    run(
        "a wrong store offset",
        mutant(&mem_row("store"), &|i| matches!(i, Ins::Row { name: "store", operand: 8 }).then(|| store(16))),
        Walk,
    );
    run("a store replaced by add", mutant(&mem_row("store"), &|i| matches!(i, Ins::Row { name: "store", operand: 8 }).then(|| Ins::row("add"))), Shape);
    run("a dropped store group", { let pos = record_with(&mem_row("store")); with_record(subject().2, pos, |e| Entry { code: drop_store_group(&e.code, 8), ..e }) }, Walk);
    run("a store of another capture's value", mutant(&mem_row("store"), &|i| (i == &Ins::get(1)).then(|| Ins::get(0))), Walk);
    run(
        "a wrong load offset",
        mutant(&mem_row("load"), &|i| matches!(i, Ins::Row { name: "load", operand: 8 }).then(|| Ins::row("load"))),
        Walk,
    );
    run("an alloc size too small", mutant(&mem_row("alloc"), &|i| (i == &Ins::at("i32.const", 16)).then(|| Ins::at("i32.const", 8))), Walk);
    run("the pack's shift changed", mutant(&mem_row("shl"), &|i| (i == &Ins::konst(32)).then(|| Ins::konst(31))), Walk);
    run("an alloc with an operand", mutant(&mem_row("alloc"), &|i| (i == &Ins::row("alloc")).then(|| Ins::at("alloc", 8))), Shape);
    assert_eq!(seen, 8);
}

/// The `store` groups of one instruction level, each `(start, end)` inclusive: `local.get rec`, `wrap`, the value's
/// reads, `store`, as `push_closure_env` emits them.
pub(super) fn store_groups(code: &[Ins]) -> Vec<(usize, usize)> {
    let is = |i: &Ins, n: &str| matches!(i, Ins::Row { name, .. } if *name == n);
    (0..code.len())
        .filter(|&i| is(&code[i], "store"))
        .filter_map(|i| (0..i).rev().find(|&j| is(&code[j], "wrap") && j > 0).map(|j| (j - 1, i)))
        .collect()
}

/// `f` applied at the first level of `code` (outermost first, then each `if` arm) where it answers; the other levels are
/// kept. `f` gets the level and its `store` groups.
pub(super) fn edit_groups(code: &[Ins], f: &dyn Fn(&[Ins], &[(usize, usize)]) -> Option<Vec<Ins>>) -> Vec<Ins> {
    fn go(code: &[Ins], f: &dyn Fn(&[Ins], &[(usize, usize)]) -> Option<Vec<Ins>>, done: &mut bool) -> Vec<Ins> {
        if !*done {
            if let Some(r) = f(code, &store_groups(code)) {
                *done = true;
                return r;
            }
        }
        code.iter()
            .map(|i| match i {
                Ins::If(t, e) => {
                    let t = go(t, f, done);
                    Ins::If(t, go(e, f, done))
                }
                other => other.clone(),
            })
            .collect()
    }
    go(code, f, &mut false)
}

/// `code` without its first `store` group at offset `offset` (the whole group, so the stack stays balanced).
pub(super) fn drop_store_group(code: &[Ins], offset: i64) -> Vec<Ins> {
    edit_groups(code, &|level, groups| {
        let (s, e) = *groups.iter().find(|(_, e)| matches!(level[*e], Ins::Row { operand, .. } if operand == offset))?;
        Some([&level[..s], &level[e + 1..]].concat())
    })
}

/// `code` with the first two `store` groups of a level exchanged (offsets kept: the stores execute in the other order).
pub(super) fn swap_store_groups(code: &[Ins]) -> Vec<Ins> {
    edit_groups(code, &|level, groups| {
        let ((s1, e1), (s2, e2)) = (*groups.first()?, *groups.get(1)?);
        (e1 < s2).then(|| [&level[..s1], &level[s2..=e2], &level[e1 + 1..s2], &level[s1..=e1], &level[e2 + 1..]].concat())
    })
}

/// Mutants of `calls_a_capturing_closure_picked_by_if`'s specialised entry, whose `If` is not in tail position:
/// `0 < x; if <alloc, store x, pack position 1> else <alloc, store x, pack position 2> end; call $c0`. The module's
/// arities are `[1, 2, 2, 1]`, so the only other position `call $c0` can be aimed at with the same arity is the entry
/// itself (3).
#[test]
fn the_capturing_if_rows_mutants_are_rejected() {
    let i = census().iter().position(|(n, ..)| *n == "calls_a_capturing_closure_picked_by_if").unwrap();
    let subject: Subject = &|| census_subject(i).unwrap();
    let code = code_of(subject);
    let Ins::If(t, e) = &code[3] else { panic!("the entry's If moved: {code:?}") };
    assert_eq!((&code[..3], &code[4..]), (&[Ins::konst(0), Ins::get(0), Ins::row("lt")][..], &[Ins::Call(0)][..]), "{code:?}");
    let with_if = |t: Vec<Ins>, e: Vec<Ins>| [&code[..3], &[Ins::If(t, e)], &code[4..]].concat();
    check("arms swapped", subject, with_if(e.clone(), t.clone()), Walk);
    check("lt -> le", subject, splice_at(&code, 2, &[Ins::row("lt")], &[Ins::row("le")]), Walk);
    check("the then arm stores 7, not x", subject, with_if(splice_at(t, 6, &[Ins::get(0)], &[Ins::konst(7)]), e.clone()), Walk);
    // dropped, or aimed at the entry (a self call, no callee), the entry calls nothing where the source calls `$c0`:
    // pairing refuses both first
    check("the call dropped", subject, code[..4].to_vec(), Layer::Pairing);
    check("the call aimed at the entry", subject, splice_at(&code, 4, &[Ins::Call(0)], &[Ins::Call(3)]), Layer::Pairing);
}
