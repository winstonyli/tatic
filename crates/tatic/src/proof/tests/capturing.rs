//! Capturing closures through the gate, step 1 (spec D1): env words are leading frame slots, a `Direct` record's
//! captures are slots `0..k`, a `Pointer` record's env word is slot 0, and `CallIndirect`'s operand is the callee's width.

use tatic_wasm::machine::{Entry, EnvAccess, Ins};

use super::gate::{applies_like_eval, compiled, gate_big, uncompiled};
use super::gate_mutants::{args_swapped, get, konst};
use crate::jit::compile::CompiledFragment;
use crate::lang::term::TermStore;
use crate::proof::gate::{Layer, Verdict};
use crate::support::samples::factorial;
use crate::testing::ins_mutate::{arities, count_call_sites, edit_call_site, with_entry, with_record};
use crate::testing::test_corpus as tc;

/// `code` with every `local.get i` read one slot up: the env word took slot 0.
fn shifted(code: &[Ins]) -> Vec<Ins> {
    code.iter()
        .map(|i| match i {
            Ins::Row { name: "local.get", operand } => get(operand + 1),
            Ins::If(t, e) => Ins::If(shifted(t), shifted(e)),
            other => other.clone(),
        })
        .collect()
}

/// `e`, the record at module position `own` that calls itself (a non-tail `Call(own)` per site), in the `Pointer`
/// layout: the env word in slot 0, the parameters one slot up, and each self call pushing `local.get 0` first.
pub(super) fn pointer_layout(e: Entry, own: usize, arities: &[usize]) -> Entry {
    let mut code = shifted(&e.code);
    for site in 0..count_call_sites(&code, own) {
        code = edit_call_site(&code, site, own, arities, tatic_wasm::wasm::table(), &|b, _call, args| b.insert(args[0].start, get(0)));
    }
    Entry { width: e.width + 1, env: EnvAccess::Pointer, code }
}

/// A `Direct` record of width 2 reading its capture: `\p. (\x. x + p) 1`, the callee `$c0` taking `p` then `x`.
/// (Replaces the shape check's refusal of an env parameter.)
#[test]
fn a_direct_record_reads_its_capture() {
    let (s, h, frag) = uncompiled(r"\p. (\x. x + p) 1");
    let records = frag.records();
    let callee = records.iter().flatten().find(|r| r.env == EnvAccess::Direct && r.width == 2);
    assert!(callee.is_some(), "no Direct record of width 2 in {:?}", frag.module);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// Factorial moved by hand to the `Pointer` layout (width 2, the parameter read at slot 1, the self call pushing
/// `local.get 0` first) is `Accepted`: the same term, read through `read_var`'s rule for a `Pointer` record.
#[test]
fn factorial_in_the_pointer_layout_is_accepted() {
    let (s, h, frag) = compiled(&factorial);
    let ars = arities(&frag);
    let frag = with_entry(frag, |e| pointer_layout(e, 0, &ars));
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
}

/// A `Direct` record whose width is not `a + |free_vars|` is the pairing's refusal, naming the position and widths.
#[test]
fn a_direct_width_that_disagrees_with_its_captures_is_rejected_by_pairing() {
    let (s, h, frag) = compiled(&tc::oversized_source_with_a_shrinking_step);
    assert_eq!(frag.records()[0].map(|r| (r.env, r.width)), Some((EnvAccess::Direct, 2)), "{:?}", frag.module);
    let frag = with_record(frag, 0, |e| Entry { width: 3, ..e });
    let v = gate_big(s, h, frag);
    let Verdict::Rejected(Layer::Pairing, why) = &v else { panic!("{v:?}") };
    assert!(why.contains("position 0") && why.contains("width 3") && why.contains("needs 2"), "{why}");
}

/// A `Pointer` record of width 0 has no slot for its env word: the width check refuses it, with no underflow.
#[test]
fn a_width_zero_pointer_record_fails_the_width_check() {
    let (s, h, frag) = compiled(&factorial);
    let frag = with_entry(frag, |e| Entry { width: 0, env: EnvAccess::Pointer, ..e });
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{v:?}");
}

/// The captures `p` and `r` of `\x. x + p + r` (`q` is not captured) are read by their rank in `free_vars`, not by the
/// binder's index: the callee is `Direct` of width 3, `Accepted`, and the two capture words swapped at the call is not.
#[test]
fn a_capture_gap_reads_by_free_vars_rank() {
    let src = r"\p q r. (\x. x + p + r) 1";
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
    assert!(matches!(&v, Verdict::Rejected(..)), "{v:?}");
}

/// A loop `g` capturing `k`, called directly: `Accepted` with the `JIT`'s answers equal to the evaluator's. Not a census row.
#[test]
fn a_capturing_direct_loop_is_accepted() {
    let src = r"\k n. (rec g m acc = if m <= 0 then acc else g (m - 1) (acc + k)) n 0";
    let (s, h, frag) = uncompiled(src);
    assert!(frag.records().iter().flatten().any(|r| r.env == EnvAccess::Direct && r.width == 3), "{:?}", frag.module);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, src);
    let argss: Vec<[i64; 2]> = [-3, 0, 7].iter().flat_map(|&k| [0, 5, 100_000].map(|n| [k, n])).collect();
    applies_like_eval(&s, h, &argss.iter().map(|a| &a[..]).collect::<Vec<_>>());
}

/// A direct `call` into a `Pointer` record (its env word pushed first, the record moved by hand) is `parse`'s refusal,
/// `NotCovered`, never `Rejected` (D1's table; Task 12 reads it).
#[test]
fn a_direct_call_into_a_pointer_record_is_refused() {
    let (s, h, frag) = compiled(&tc::let_bound_factorial_10);
    let ars = arities(&frag);
    let at = frag.entry().code.clone();
    assert_eq!(count_call_sites(&at, 0), 1, "{at:?}");
    let frag = with_record(frag, 0, |e| pointer_layout(e, 0, &ars));
    let caller = edit_call_site(&at, 0, 0, &ars, tatic_wasm::wasm::table(), &|b, _i, args| {
        b.splice(args[0].start..args[0].start, [konst(0), Ins::Row { name: "wrap", operand: 0 }]);
    });
    let frag: CompiledFragment = with_entry(frag, |e| Entry { code: caller, ..e });
    let v: Verdict = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::NotCovered(_)), "{v:?}");
}
