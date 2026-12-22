//! The loop form through the gate (spec 2026-11-12-proved-loop-form-design.md): a self tail call written as `Set`s
//! and a `Br` is `Accepted` on the O3 spike's targets, and its 54 mutants are rejected at the layers that spike
//! recorded (`docs/tier-cycle/`, "v0.8's build: measurements and checks"). Every list starts from the `Call` form
//! (`call_form_frag`), so the tests read the same after the lowering emits the loop form.
use tatic_wasm::machine::{Entry, Ins};

use super::gate::{big, compiled};
use super::gate_mutants::clip;
use crate::jit::compile::{CompiledFragment, Item};
use crate::jit::lower_wat::{loop_form, rev_slots};
use crate::lang::term::{Hash, TermStore};
use crate::gate::{gate, Layer, Verdict};
use crate::support::samples::{
    capturing_closure_loop, factorial, fib, partial_application_loop, source, tail_recursive_loop_with_pap_producing_root_self_call_arg,
};
use crate::testing::ins_mutate::{body_pos, with_record};

type Build = Box<dyn Fn(&mut TermStore) -> Hash + Send + Sync>;
type Transform = Box<dyn Fn(&[Ins], usize, usize) -> Vec<Ins>>;

const SUM: &str = "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (add acc n))))";
/// A second sum-shaped loop with the argument order and the accumulator update swapped.
const SUM2: &str = "(rec f (acc n) (if (le n 0) acc (f (add acc n) (sub n 1))))";

/// `code` with each tail `[Set(arity-1) .. Set(0), Br]` mapped back to `Call(own)`: the inverse of `loop_form` with the
/// reversed slots.
pub(super) fn call_form(code: &[Ins], own: usize, arity: usize) -> Vec<Ins> {
    let suffix: Vec<Ins> = rev_slots(arity).into_iter().map(Ins::set).chain([Ins::Br]).collect();
    let mut out = code.to_vec();
    if out.ends_with(&suffix) {
        out.truncate(out.len() - suffix.len());
        out.push(Ins::Call(own));
    } else if let Some(Ins::If(t, e)) = out.last_mut() {
        *t = call_form(t, own, arity);
        *e = call_form(e, own, arity);
    }
    out
}

/// `frag` with `call_form` applied to every record, at its own position and arity.
pub(super) fn call_form_frag(mut frag: CompiledFragment) -> CompiledFragment {
    for item in &mut frag.module {
        if let Item::Func { pos, entry, .. } = item {
            entry.code = call_form(&entry.code, *pos, entry.width);
        }
    }
    frag
}

/// `code` with the `n`th (pre-order) `Call(own)` replaced by `repl`, the rest of its sequence dropped if `truncate`.
fn replace_nth_call(code: &[Ins], own: usize, n: &mut usize, repl: &[Ins], truncate: bool) -> Vec<Ins> {
    let mut out = vec![];
    for ins in code {
        match ins {
            Ins::If(t, e) => out.push(Ins::If(replace_nth_call(t, own, n, repl, truncate), replace_nth_call(e, own, n, repl, truncate))),
            Ins::Call(j) if *j == own => {
                if *n == 0 {
                    out.extend(repl.iter().cloned());
                    *n = usize::MAX;
                    if truncate {
                        return out;
                    }
                } else {
                    *n = n.wrapping_sub(1);
                    out.push(ins.clone())
                }
            }
            other => out.push(other.clone()),
        }
    }
    out
}

/// The position of the first callee other than `own` that `code` calls.
fn callee_of(code: &[Ins], own: usize) -> usize {
    code.iter()
        .find_map(|i| match i {
            Ins::Call(j) if *j != own => Some(*j),
            Ins::If(t, e) => Some(callee_of(t, own)).filter(|j| *j != own).or_else(|| Some(callee_of(e, own)).filter(|j| *j != own)),
            _ => None,
        })
        .unwrap_or(own)
}

/// `code` with each `Call(j)` removed (the callee's call dropped).
fn strip_call(code: &[Ins], j: usize) -> Vec<Ins> {
    code.iter()
        .filter(|i| **i != Ins::Call(j))
        .map(|i| match i {
            Ins::If(t, e) => Ins::If(strip_call(t, j), strip_call(e, j)),
            o => o.clone(),
        })
        .collect()
}

/// The gate's verdict on the `Call`-form code of the record that holds the loop (`body_pos`) transformed by
/// `code(list, own, arity)`, and that code.
fn run(b: &Build, code: &dyn Fn(&[Ins], usize, usize) -> Vec<Ins>) -> (Verdict, Vec<Ins>) {
    let (s, h, frag) = compiled(&**b);
    let frag = call_form_frag(frag);
    let own = body_pos(&frag);
    let rec = frag.records()[own].expect("the loop's record").clone();
    let new = code(&rec.code, own, rec.width);
    let mutant = with_record(frag, own, |e| Entry { code: new.clone(), ..e });
    (big(move || gate(tatic_wasm::wasm::table(), &s, h, &mutant)), new)
}

fn the_loop_form(c: &[Ins], own: usize, arity: usize) -> Vec<Ins> {
    loop_form(c, own, &rev_slots(arity))
}

fn targets() -> Vec<(&'static str, Build)> {
    vec![
        ("capturing_closure_loop", Box::new(capturing_closure_loop)),
        ("SUM", Box::new(|s| source(s, SUM))),
        ("SUM2", Box::new(|s| source(s, SUM2))),
        ("partial_application_loop", Box::new(partial_application_loop)),
        // a module with a callee: the loop's argument comes from a call to position 0
        ("tail_pap (callee at 0)", Box::new(tail_recursive_loop_with_pap_producing_root_self_call_arg)),
        ("held_out_b", Box::new(crate::testing::test_corpus::held_out_b)),
    ]
}

#[test]
fn setbr_targets_are_accepted() {
    for (name, b) in targets() {
        let (v, code) = run(&b, &the_loop_form);
        println!("{name}: {v:?}\n    {code:?}");
        assert!(format!("{code:?}").contains("Br"), "{name}: no loop form");
        assert_eq!(v, Verdict::Accepted, "{name}");
    }
}

/// Each mutant is rejected at the layer the O3 spike recorded; every verdict is printed first, so an unexpected one is
/// read, not hidden.
#[test]
fn setbr_mutants_are_rejected() {
    let mut ms: Vec<(String, Build, Transform, Layer)> = vec![];
    let two_arg: Vec<(&'static str, fn() -> Build)> = vec![
        ("capturing_closure_loop", || Box::new(capturing_closure_loop)),
        ("SUM", || Box::new(|s| source(s, SUM))),
        ("SUM2", || Box::new(|s| source(s, SUM2))),
    ];
    for (name, mk) in &two_arg {
        let mut add = |what: &str, f: Transform, layer: Layer| ms.push((format!("{name}: {what}"), mk(), f, layer));
        add("(a) Sets in forward order [0,1]", Box::new(|c, o, _| loop_form(c, o, &[0, 1])), Layer::Walk);
        add("(b1) one Set dropped (only slot 1)", Box::new(|c, o, _| loop_form(c, o, &[1])), Layer::Shape);
        add("(b2) one Set dropped (only slot 0)", Box::new(|c, o, _| loop_form(c, o, &[0])), Layer::Shape);
        add("(b3/g) Br with no Sets, args changed", Box::new(|c, o, _| loop_form(c, o, &[])), Layer::Shape);
        add("(h1) both Sets to slot 0", Box::new(|c, o, _| loop_form(c, o, &[0, 0])), Layer::Walk);
        add("(d) Set to slot 2 >= arity 2 (a scratch slot; the loop leaves slot 1 unset)", Box::new(|c, o, _| loop_form(c, o, &[2, 0])), Layer::Walk);
        add("(d2) three Sets (underflow)", Box::new(|c, o, _| loop_form(c, o, &[2, 1, 0])), Layer::Shape);
        add(
            "(f) post-code `+1` after the if, Br in the else arm",
            Box::new(|c, o, a| [the_loop_form(c, o, a), vec![Ins::konst(1), Ins::row("add")]].concat()),
            Layer::Walk,
        );
        add(
            "(f3) arms swapped (Br in the then arm)",
            Box::new(|c, o, a| {
                let mut v = the_loop_form(c, o, a);
                if let Some(Ins::If(t, e)) = v.last_mut() {
                    std::mem::swap(t, e)
                }
                v
            }),
            Layer::Walk,
        );
        add(
            "(h4) a Set before the body changes a parameter the body then reads",
            Box::new(|c, o, a| [vec![Ins::get(1), Ins::konst(1), Ins::row("add"), Ins::set(1)], the_loop_form(c, o, a)].concat()),
            Layer::Walk,
        );
        add("(g) the list is only [Br]", Box::new(|_, _, _| vec![Ins::Br]), Layer::Walk);
        add(
            "(g2) Br first, the rest of the body after it",
            Box::new(|c, o, a| [vec![Ins::Br], the_loop_form(c, o, a)].concat()),
            Layer::Shape,
        );
        add(
            "(g3) both arms end in Br",
            Box::new(|c, o, a| {
                let mut v = the_loop_form(c, o, a);
                if let Some(Ins::If(t, _)) = v.last_mut() {
                    *t = vec![Ins::Br]
                }
                v
            }),
            Layer::Walk,
        );
        add(
            "(g4) a Br that is not last in its arm",
            Box::new(|c, o, a| {
                let mut v = the_loop_form(c, o, a);
                if let Some(Ins::If(_, e)) = v.last_mut() {
                    e.push(Ins::konst(7))
                }
                v
            }),
            Layer::Shape,
        );
    }
    // (c) a Br for a non-tail self call
    ms.push((
        "factorial: (c1) Call(0) -> [Set0, Br], `mul` after it dropped".into(),
        Box::new(factorial),
        Box::new(|c, o, _| replace_nth_call(c, o, &mut 0, &[Ins::set(0), Ins::Br], true)),
        Layer::Shape,
    ));
    ms.push((
        "factorial: (c2) Call(0) -> [Set0, Br], `mul` left after it".into(),
        Box::new(factorial),
        Box::new(|c, o, _| replace_nth_call(c, o, &mut 0, &[Ins::set(0), Ins::Br], false)),
        Layer::Walk,
    ));
    ms.push((
        "factorial: (c3) Call(0) -> Br alone, rest dropped".into(),
        Box::new(factorial),
        Box::new(|c, o, _| replace_nth_call(c, o, &mut 0, &[Ins::Br], true)),
        Layer::Shape,
    ));
    for (k, which, c4) in [(0usize, "first", Layer::Walk), (1, "second", Layer::Shape)] {
        ms.push((
            format!("fib: (c4) {which} Call(0) -> [Set0, Br], rest of the arm dropped"),
            Box::new(fib),
            Box::new(move |c, o, _| replace_nth_call(c, o, &mut { k }, &[Ins::set(0), Ins::Br], true)),
            c4,
        ));
        ms.push((
            format!("fib: (c5) {which} Call(0) -> [Set0, Br], rest of the arm left"),
            Box::new(fib),
            Box::new(move |c, o, _| replace_nth_call(c, o, &mut { k }, &[Ins::set(0), Ins::Br], false)),
            Layer::Walk,
        ));
    }
    // (e) Br with a callee call pending, on the module whose loop argument comes from a call to position 0
    let tp = || -> Build { Box::new(tail_recursive_loop_with_pap_producing_root_self_call_arg) };
    ms.push((
        "tail_pap: (e1) both Calls dropped, [Br] after the callee's arguments (callee pending)".into(),
        tp(),
        Box::new(|c, o, _| replace_nth_call(&strip_call(c, callee_of(c, o)), o, &mut 0, &[Ins::Br], true)),
        Layer::Shape,
    ));
    ms.push((
        "tail_pap: (e4) the code still calls position 0 (in the then arm, value-equal), the else arm is [.. callee args, Br]".into(),
        tp(),
        Box::new(|_, _, _| {
            vec![
                Ins::get(0),
                Ins::konst(0),
                Ins::row("le"),
                Ins::If(vec![Ins::konst(0), Ins::get(0), Ins::Call(0)], vec![Ins::konst(0), Ins::get(0), Ins::konst(1), Ins::row("sub"), Ins::Br]),
            ]
        }),
        Layer::Shape,
    ));
    ms.push((
        "tail_pap: (e2) callee Call kept, the self Call -> [Br] (no Set)".into(),
        tp(),
        Box::new(|c, o, _| loop_form(c, o, &[])),
        Layer::Shape,
    ));
    ms.push((
        "tail_pap: (e3) callee Call dropped, its pending args' top written by Set0, then Br (value-equal, callee skipped)".into(),
        tp(),
        Box::new(|c, o, _| loop_form(&strip_call(c, callee_of(c, o)), o, &[0])),
        Layer::Shape,
    ));
    ms.push((
        "tail_pap: (d3) Set to slot 1, a scratch slot of the width-2 frame (entry arity 1), then Br (parameter slot 0 unset)".into(),
        tp(),
        Box::new(|c, o, _| loop_form(c, o, &[1])),
        Layer::Walk,
    ));
    assert_eq!(ms.len(), 54, "the O3 spike's mutants");
    let mut bad = vec![];
    for (label, b, f, want) in &ms {
        let (v, code) = run(b, &**f);
        println!("{label}\n    verdict {}\n    code {}", clip(format!("{v:?}")), clip(format!("{code:?}")));
        match &v {
            Verdict::Rejected(l, _) if l == want => {}
            Verdict::Rejected(l, _) => bad.push(format!("{label}: rejected at {l:?}, expected {want:?}")),
            other => bad.push(format!("{label}: NOT REJECTED: {}", clip(format!("{other:?}")))),
        }
    }
    assert!(bad.is_empty(), "unexpected verdicts:\n{}", bad.join("\n"));
}

/// A tail self call whose argument holds a non-tail self call: only the tail one becomes the loop form.
#[test]
fn a_mixed_self_call_body_is_accepted() {
    let b: Build = Box::new(|s| source(s, "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (add acc (f (sub n 1) 0)))))"));
    let (v, code) = run(&b, &the_loop_form);
    assert!(format!("{code:?}").contains("Br"), "{code:?}");
    assert!(format!("{code:?}").contains("Call"), "the non-tail self call stays a Call: {code:?}");
    assert_eq!(v, Verdict::Accepted);
}

/// A no-op `[get 0, Set 0]` before the loop form: the `Set`'s frame rebuild reduces.
#[test]
fn a_no_op_set_prelude_is_accepted() {
    let b: Build = Box::new(|s| source(s, SUM));
    let (v, _) = run(&b, &|c, o, a| [vec![Ins::get(0), Ins::set(0)], the_loop_form(c, o, a)].concat());
    assert_eq!(v, Verdict::Accepted);
}

/// Dead code after a `Br` (the stack under it and the code after it) still validates once printed: the loop wrapper
/// gives `br $top` its label, and wasm types the code after a `br` as unreachable.
#[test]
fn dead_code_after_br_validates() {
    let engine = wasmtime::Engine::default();
    let lists = [
        vec![Ins::get(0), Ins::konst(0), Ins::row("le"), Ins::If(vec![Ins::get(1)], vec![Ins::Br, Ins::get(0), Ins::row("add")])],
        vec![Ins::get(0), Ins::konst(0), Ins::row("le"), Ins::If(vec![Ins::get(1)], vec![Ins::konst(1), Ins::Br, Ins::row("add")])],
    ];
    for code in lists {
        let e = Entry { width: 2, env: tatic_wasm::machine::EnvAccess::Direct, code: code.clone() };
        let mut wat = String::from("(module\n");
        tatic_wasm::print::print_func(&tatic_wasm::wasm::table(), &[], 0, 0, &e, &mut wat);
        wat.push_str("  (export \"f\" (func $f))\n)\n");
        let bytes = wat::parse_str(&wat).unwrap_or_else(|err| panic!("{code:?} parses: {err}\n{wat}"));
        wasmtime::Module::new(&engine, &bytes).unwrap_or_else(|err| panic!("{code:?} validates: {err}\n{wat}"));
    }
}

/// The number of records in `wat` whose text holds a `return_call` of their own label.
fn self_return_calls(wat: &str) -> usize {
    wat.split("(func ").skip(1).filter(|f| {
        let label = f.split_whitespace().next().unwrap_or("");
        f.lines().any(|l| l.trim() == format!("return_call {label}"))
    })
    .count()
}

/// The ROADMAP v0.9 check: the shipped loops, compiled as the lowering emits them (no `call_form_frag`), gate
/// `Accepted` and print `br $top` with no self `return_call`.
#[test]
fn the_shipped_loops_install_in_loop_form() {
    let shipped: [(&str, Build); 4] = [
        ("capturing_closure_loop", Box::new(capturing_closure_loop)),
        ("held_out_b", Box::new(crate::testing::test_corpus::held_out_b)),
        ("gcd", Box::new(crate::support::samples::gcd)),
        // `%` in the loop's base leaf, outside the tail call's arguments
        ("mod in a loop's base leaf", Box::new(|s: &mut TermStore| source(s, "(lam (n) ((rec g (m acc) (if (le m 0) (mod acc 7) (g (sub m 1) (add acc m)))) n 0))"))),
    ];
    for (name, b) in shipped {
        let (v, wat) = big(move || {
            let (s, h, frag) = compiled(&*b);
            (gate(tatic_wasm::wasm::table(), &s, h, &frag), frag.wat())
        });
        assert_eq!(v, Verdict::Accepted, "{name}");
        assert!(wat.contains("br $top"), "{name}: {wat}");
        assert_eq!(self_return_calls(&wat), 0, "{name}: {wat}");
    }
}
