//! Capturing closures through the gate, step 1 (spec D1): env words are leading frame slots, a `Direct` record's
//! captures are slots `0..k`, a `Pointer` record's env word is slot 0, and `CallIndirect`'s operand is a table index.

use tatic_wasm::machine::{Entry, EnvAccess, Ins};

use super::gate::{checked, compiled, gate_big, lowered_with, uncompiled, Built};
use super::gate_mutants::args_swapped;
use crate::jit::compile::CompiledFragment;
use crate::jit::JitEngine;
use crate::lang::term::TermStore;
use crate::gate::{Layer, Verdict};
use crate::support::samples::factorial;
use crate::testing::ins_mutate::{arities, body_pos, count_call_sites, edit_call_site, with_entry, with_record};
use crate::testing::test_corpus as tc;

/// `code` with every `local.get i` read one slot up: the env word took slot 0.
fn shifted(code: &[Ins]) -> Vec<Ins> {
    code.iter()
        .map(|i| match i {
            Ins::Row(r) if r.name() == "local.get" => Ins::get(r.operand() + 1),
            Ins::If(t, e) => Ins::If(shifted(t), shifted(e)),
            other => other.clone(),
        })
        .collect()
}

/// `e`, the record at module position `own` that calls itself (a non-tail `Call(own)` per site), in the `Pointer`
/// layout: the env word in slot 0, the parameters one slot up, and each self call pushing `local.get 0` first.
pub(super) fn pointer_layout(e: Entry, own: usize, arities: &crate::testing::ins_mutate::Arities) -> Entry {
    let mut code = shifted(&e.code);
    for site in 0..count_call_sites(&code, own) {
        code = edit_call_site(&code, site, own, arities, tatic_wasm::wasm::table(), &|b, _call, args| b.insert(args[0].start, Ins::get(0)));
    }
    Entry { width: e.width + 1, env: EnvAccess::Pointer, code }
}

/// A `Direct` record of width 2 reading its capture: `\p. (\x. x + p) 1`, the callee `$c0` taking `p` then `x`.
/// (Replaces the shape check's refusal of an env parameter.)
#[test]
fn a_direct_record_reads_its_capture() {
    let (s, h, frag) = uncompiled("(lam (p) (let (x 1) (add x p)))");
    let records = frag.records();
    let callee = records.iter().flatten().find(|r| r.env == EnvAccess::Direct && r.width == 2);
    assert!(callee.is_some(), "no Direct record of width 2 in {:?}", frag.module);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// Factorial's loop record moved by hand to the `Pointer` layout (width 2, the parameter read at slot 1, the self call
/// pushing `local.get 0` first), called by the entry that forwards its argument with the env word pushed first, is
/// `Accepted`: the same term, read through `read_var`'s rule for a `Pointer` record.
#[test]
fn factorial_in_the_pointer_layout_is_accepted() {
    let (s, h, frag) = pointer_called_directly(&factorial);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// A `Direct` record whose width is not `a + |captures|` (the reading's, `Positions::caps`) is the pairing's refusal, naming the position and widths.
#[test]
fn a_direct_width_that_disagrees_with_its_captures_is_rejected_by_pairing() {
    let (s, h, frag) = compiled(&tc::oversized_source_with_a_shrinking_step);
    assert_eq!(frag.records()[1].map(|r| (r.env, r.width)), Some((EnvAccess::Direct, 2)), "{:?}", frag.module);
    let frag = with_record(frag, 1, |e| Entry { width: 3, ..e });
    let v = gate_big(s, h, frag);
    let Verdict::Rejected(Layer::Pairing, why) = &v else { panic!("{v:?}") };
    assert!(why.contains("position 1") && why.contains("width 3") && why.contains("needs 2"), "{why}");
}

/// A `Pointer` record of width 0 has no slot for its env word: the width check refuses it, with no underflow.
#[test]
fn a_width_zero_pointer_record_fails_the_width_check() {
    let (s, h, frag) = compiled(&factorial);
    let p = body_pos(&frag);
    let frag = with_record(frag, p, |e| Entry { width: 0, env: EnvAccess::Pointer, ..e });
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{v:?}");
}

/// The captures `p` and `r` of `\x. x + p + r` (`q` is not captured) are read by their rank in `free_vars`, not by the
/// binder's index: the callee is `Direct` of width 3, `Accepted`, and the two capture words swapped at the call is not.
#[test]
fn a_capture_gap_reads_by_free_vars_rank() {
    let src = "(lam (p q r) (let (x 1) (add (add x p) r)))";
    let (s, h, frag) = uncompiled(src);
    let callee = frag.records()[0].map(|r| (r.env, r.width));
    assert_eq!(callee, Some((EnvAccess::Direct, 3)), "{:?}", frag.module);
    let ars = arities(&frag);
    let entry = frag.entry().code.clone();
    assert_eq!(count_call_sites(&entry, 0), 1, "{entry:?}");
    let swapped = edit_call_site(&entry, 0, 0, &ars, tatic_wasm::wasm::table(), &|b, i, args| {
        assert!(args_swapped(b, i, args));
    });
    assert_ne!(swapped, entry);
    let (s2, h2, frag2) = uncompiled(src);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mutant = with_entry(frag2, |e| Entry { code: swapped, ..e });
    let v = gate_big(s2, h2, mutant);
    assert!(matches!(&v, Verdict::Rejected(Layer::Walk, _)), "{v:?}");
}

/// `compile::build`, but every environment is laid out in the reverse of the reading's order (a builder that takes its own
/// capture order, here a reversed copy of `Positions::caps`).
fn reversed_layout(s: &TermStore, h: crate::lang::term::Hash) -> Option<Built> {
    let reach = crate::gate::reach::closures(s, h).ok()?;
    let mut positions = reach.positions.clone();
    positions.caps.iter_mut().for_each(|c| c.reverse());
    let (m, sources) = crate::jit::compile::build_unchecked(s, h, &positions, &reach.nested).ok()?;
    Some((m, sources, reach.sites))
}

/// The reading owns what a lambda captures (`Positions::caps`) and the gate takes it from there, not from a walk of its own:
/// a builder that lays the callee's two captures out the other way round (its record and the caller's words both agree
/// with each other) is not the reading's layout, so the gate refuses it (`Rejected(Walk)`), where the reading's own is
/// `Accepted`. A fault in the reading's list itself is outside this: both sides would take it.
#[test]
fn a_builder_that_lays_captures_out_in_another_order_than_the_reading_is_rejected() {
    let src = "(lam (p q r) (let (x 1) (add (sub x p) r)))";
    let (s, h, frag) = lowered_with(src, checked);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let (s, h, frag) = lowered_with(src, reversed_layout);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Walk, _)), "{v:?}");
}

/// A loop `g` capturing `k`, called directly: `Accepted` with the `JIT`'s answers equal to the evaluator's. Not a census row.
#[test]
fn a_capturing_direct_loop_is_accepted() {
    let src = "(lam (k n) ((rec g (m acc) (if (le m 0) acc (g (sub m 1) (add acc k)))) n 0))";
    let (s, h, frag) = uncompiled(src);
    assert!(frag.records().iter().flatten().any(|r| r.env == EnvAccess::Direct && r.width == 3), "{:?}", frag.module);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, src);
    let mut jit = JitEngine::new();
    for k in [-3, 0, 7] {
        for n in [0, 5, 100_000] {
            assert_eq!(jit.apply(&s, h, &[k, n]), crate::lang::eval::apply_term(&s, h, &[k, n]), "k={k} n={n}");
        }
    }
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0), "the loop runs as installed code: {:?}", jit.stats);
}

/// `build`'s term with the record `p` its entry's one direct `call` targets (read before any edit) moved by hand to the
/// `Pointer` layout, and that call pushing the env word, `wrap(Record [])` (`i32.const 0; i32.wrap_i64`), before its
/// arguments. Not `body_pos`: a width-0 entry has none, and the spliced entry no longer forwards.
pub(super) fn pointer_called_directly(build: &dyn Fn(&mut TermStore) -> crate::lang::term::Hash) -> (TermStore, crate::lang::term::Hash, CompiledFragment) {
    let (s, h, frag) = compiled(build);
    let ars = arities(&frag);
    let at = frag.entry().code.clone();
    let mut callees = vec![];
    tatic_wasm::machine::visit_ins(&at, &mut |i| {
        if let Ins::Call(q) = i {
            callees.push(*q);
        }
    });
    let [p] = callees[..] else { panic!("the entry makes one call: {at:?}") };
    assert_eq!(count_call_sites(&at, p), 1, "{at:?}");
    let frag = with_record(frag, p, |e| pointer_layout(e, p, &ars));
    let caller = edit_call_site(&at, 0, p, &ars, tatic_wasm::wasm::table(), &|b, _i, args| {
        b.splice(args[0].start..args[0].start, [Ins::konst(0), Ins::row("wrap")]);
    });
    (s, h, with_entry(frag, |e| Entry { code: caller, ..e }))
}

/// A direct `call` into a `Pointer` record (its env word pushed first, the record moved by hand) is read by `parse` as
/// `Call(pos, [wrap(Record [])] ++ args)` (step 4, y2): `Accepted`.
#[test]
fn a_direct_call_into_a_pointer_record_is_accepted() {
    let (s, h, frag) = pointer_called_directly(&tc::let_bound_factorial_10);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// Step 4 (y2), a lowered term: the capturing combinator `\x. x + k` is called directly (`call $c0`) and passed as a
/// value (`call_indirect`). Since the gate numbers each lambda occurrence (stage 2), the two occurrences are two records,
/// a `Direct` one and a `Pointer` one; the direct call into a `Pointer` record is `a_direct_call_into_a_pointer_record_is_accepted`'s.
/// `Accepted`, for the unary term and an arity-2 one.
#[test]
fn a_capturing_combinator_called_directly_and_as_a_value_is_accepted() {
    for src in ["(lam (k) (add (let (x 1) (add x k)) (let (f (lam (x) (add x k))) (f 2))))", "(lam (k) (add ((let (x 1) (lam (y) (add (add x y) k))) 2) (let (f (lam (x y) (add (add x y) k))) (f 2 3))))"] {
        let (s, h, frag) = uncompiled(src);
        let wat = frag.wat();
        // each occurrence of the literal is its own position (the gate numbers them): the one called directly is `Direct`,
        // the one passed as a value is the `Pointer` record the table holds
        let envs: Vec<_> = frag.records().iter().flatten().map(|r| r.env).collect();
        assert!(envs.contains(&EnvAccess::Pointer) && envs.contains(&EnvAccess::Direct), "{src}: {envs:?} {wat}");
        assert!(wat.contains("call $c0") && wat.contains("call_indirect"), "{src}: {wat}");
        assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{src}");
    }
}

/// A `let`-bound `rec` closure value `w`. Measured at step 4 (Task 12): the lowering gives `w` the `Pointer` layout
/// (records `Direct 2, Pointer 3, Direct 3, Direct 2`; `w` is `$c1`) and calls `w n 0` through `call_indirect`, not
/// `call $c1` (a `let`-bound variable's call is a closure call). The entry (position 3) builds `w`'s `rec` closure value,
/// which `parse` reads like a lambda's (decision q1, 2026-11-16).
#[test]
fn a_let_bound_rec_closure_value_is_accepted() {
    let src = "(lam (k n) (let (w (rec g (m acc) (if (le m 0) acc (g (sub m 1) (add acc k))))) (add (w n 0) ((rec f (i h) (if (le i 0) (h n 0) (f (sub i 1) h))) 1 w))))";
    let (s, h, frag) = uncompiled(src);
    let wat = frag.wat();
    let layout: Vec<_> = frag.records().iter().map(|r| r.map(|e| (e.env, e.width))).collect();
    assert_eq!(layout[1], Some((EnvAccess::Pointer, 3)), "{layout:?}\n{wat}");
    assert!(wat.contains("call_indirect") && !wat.contains("call $c1"), "{wat}");
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// A record that forwards its own captures to a `Direct` callee: the callee's capture words are read in the caller by
/// `read_var`, whether the caller is a lambda or a `rec` (a self binder between its parameters and its captures).
#[test]
fn a_record_forwarding_its_captures_to_a_direct_callee_is_accepted() {
    for src in ["(lam (p q) (let (r 1) (let (x r) (add (add x p) q))))", "(lam (p q) ((rec g (m) (if (le m 0) 0 (let (x m) (add (add x p) q)))) 3))"] {
        let (s, h, frag) = uncompiled(src);
        let shapes: Vec<_> = frag.records().iter().flatten().map(|r| (r.env, r.width)).collect();
        let wide = shapes.iter().filter(|&&(env, w)| env == EnvAccess::Direct && w == 3).count();
        assert!(wide >= 2, "{src}: the caller and the callee are both Direct of width 3: {shapes:?}");
        assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{src}");
    }
}

/// Step 2 (D6): `f (g 1 2) 3` holds two heads at once, `f`'s while its first argument evaluates `g`'s, so the allocator
/// hands them different slots. The record that makes the calls has two `local.set`s of different slots, is `Accepted`,
/// and the installed code answers as `eval` does.
#[test]
fn nested_head_slots_do_not_collide() {
    let src = "(lam (x) ((let (f (lam (a b) (add a b))) (lam (g) (f (g 1 2) 3))) (lam (a b) (sub a b))))";
    let (s, h, frag) = uncompiled(src);
    let mut sets = vec![];
    for r in frag.records().iter().flatten() {
        let mut here = vec![];
        tatic_wasm::machine::visit_ins(&r.code, &mut |i| {
            if let Ins::Row(r) = i
                && r.name() == "local.set"
            {
                here.push(r.operand());
            }
        });
        if here.len() == 2 {
            sets.push(here);
        }
    }
    assert_eq!(sets.len(), 1, "one record holds the two heads: {:?}", frag.module);
    assert_ne!(sets[0][0], sets[0][1], "the two heads share a slot: {sets:?}");
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, src);
    let mut jit = JitEngine::new();
    for x in [0, 5] {
        assert_eq!(jit.apply(&s, h, &[x]), crate::lang::eval::apply_term(&s, h, &[x]), "x={x}");
    }
    assert!(jit.stats.compiled >= 1 && jit.stats.interpreted == 0, "the applies run as installed code: {:?}", jit.stats);
}

/// Step 3 (D4): a capturing closure value, `\x g. g (\y. x + y)`, passes a record's address through the `$alloc`/`store`
/// rows and is `Accepted`.
#[test]
fn a_capturing_closure_value_is_accepted() {
    let (s, h, frag) = uncompiled("(lam (x g) (g (lam (y) (add x y))))");
    let code = format!("{:?}", frag.module);
    assert!(code.contains("\"store\"") && code.contains("\"alloc\""), "the closure value is built by rows: {code}");
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// A loop `g` capturing `k`, reached through `call_indirect` (its env behind a pointer, read by `load`). The second term
/// of `lower_wat.rs#env_word_loops_run_and_match_eval`; not a census row. `NotCovered` at step 3, at the entry that builds
/// `g`'s closure value, until `parse` read a `rec` closure value (decision q1, 2026-11-16); the `JIT`'s answers equal the
/// evaluator's.
#[test]
fn a_capturing_pointer_loop_built_as_a_rec_closure_value_is_accepted() {
    let src = "(lam (k n) ((rec f (i h) (if (le i 0) (h n 0) (f (sub i 1) h))) 1 (rec g (m acc) (if (le m 0) acc (g (sub m 1) (add acc k))))))";
    let (s, h, frag) = uncompiled(src);
    assert!(frag.records().iter().flatten().any(|r| r.env == EnvAccess::Pointer && tatic_wasm::machine::holds_br(&r.code)), "{:?}", frag.module);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, src);
    let mut jit = JitEngine::new();
    for k in [-3, 0, 7] {
        for n in [0, 5, 100] {
            assert_eq!(jit.apply(&s, h, &[k, n]), crate::lang::eval::apply_term(&s, h, &[k, n]), "k={k} n={n}");
        }
    }
    assert!(jit.stats.compiled >= 1 && jit.stats.interpreted == 0, "the loop runs as installed code: {:?}", jit.stats);
}

/// Step 3 (D4): `Record` and the lowering's `push_closure_env` store captures in one order. A `Pointer` record whose body
/// makes a closure of two of its own captures reads the second capture through the memory after the first store, so
/// swapping the two stores' offsets parts from the source: `Accepted`, then `Rejected` by the walk.
#[test]
fn record_and_push_closure_env_store_captures_in_one_order() {
    use super::gate_mutants::{check_frag, retarget, swap_store_groups};
    // `g` is a lambda of the term, not an entry parameter (whose class is empty): the closure it is handed is in a table,
    // so its record is read by the statement and a changed store order is seen
    let src = "(lam (a b) (let (g (lam (h) ((h 0) 2))) (g (lam (u) (if (le u 0) (lam (y) (add (add a b) y)) (lam (y) (add (sub a b) y)))))))";
    let stores = |e: &Entry| {
        let mut n = 0;
        tatic_wasm::machine::visit_ins(&e.code, &mut |i| n += usize::from(matches!(i, Ins::Row(r) if r.name() == "store")));
        n
    };
    let (_, _, frag) = uncompiled(src);
    let pos = frag.records().iter().position(|r| r.is_some_and(|e| e.env == EnvAccess::Pointer && stores(e) >= 2)).unwrap_or_else(|| panic!("a Pointer record that stores two captures: {:?}", frag.module));
    let subject = || uncompiled(src);
    assert_eq!(gate_big_of(&subject), Verdict::Accepted);
    let reordered = with_record(subject().2, pos, |e| Entry { code: swap_store_groups(&e.code), ..e });
    check_frag("the two stores executed in the other order", &subject, reordered, Layer::Walk);
    let swapped = with_record(subject().2, pos, |e| Entry { code: retarget(&retarget(&retarget(&e.code, "store", 0, 99), "store", 8, 0), "store", 99, 8), ..e });
    check_frag("the two stores' offsets swapped", &subject, swapped, Layer::Walk);
}

fn gate_big_of(subject: &dyn Fn() -> (TermStore, crate::lang::term::Hash, CompiledFragment)) -> Verdict {
    let (s, h, f) = subject();
    gate_big(s, h, f)
}
