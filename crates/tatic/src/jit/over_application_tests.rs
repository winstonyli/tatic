//! A `Rec` closure over-applied by fewer arguments than it has arrows (spec D4): the JIT answers like `eval`.
//!
//! The saturated call of each term returns a `Rec` closure value, and the extra arguments leave it short of its
//! arrows, so the `CallUnknown` it reaches has another width than the closure. Curry expands the `Rec` into an exact curried
//! call (spec D1), so each installs.

use crate::jit::JitEngine;
use crate::lang::eval;
use crate::lang::term::TermStore;
use crate::support::samples::source;

/// `jit.apply` equals `eval::apply_term` for every `n` in `0..17` and at 1000, and the term installs once.
fn agrees_with_eval_and_installs(src: &str) {
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let mut jit = JitEngine::new();
    for n in (0..17).chain([1000]) {
        assert_eq!(jit.apply(&s, h, &[n]).unwrap(), eval::apply_term(&s, h, &[n]).unwrap(), "n = {n}");
    }
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0), "{:?}", jit.stats);
}

#[test]
fn a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_h() {
    agrees_with_eval_and_installs(
        "(lam (n) (if (eq n 1000) (let (g ((let (a (add n 1)) (let (k (rec f (b c) (if (le b 0) c (f (sub b 1) (add c a))))) k)) 5)) (g 9)) (mul n 2)))",
    );
}

#[test]
fn a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_l() {
    agrees_with_eval_and_installs(
        "(lam (n) (if (eq n 1000) (let (g ((let (a (add n 1)) (let (k (rec f (b c d) (if (le b 0) (add c d) (f (sub b 1) (add c a) d)))) k)) 5)) (g 8 9)) (mul n 2)))",
    );
}

#[test]
fn a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_m() {
    agrees_with_eval_and_installs(
        "(lam (n) (if (eq n 1000) (let (g ((let (a (add n 1)) (let (k (rec f (b c d) (if (le b 0) (add c d) (f (sub b 1) (add c a) d)))) k)) 5 6)) (g 9)) (mul n 2)))",
    );
}

#[test]
fn the_uncurried_over_application_sources_install_and_agree() {
    // Spec D4's flat sources: the over-applied lambda's result is a closure used as a value (a captured `n`, then the
    // computed variant), and the term installs.
    for (src, inputs) in [
        ("(lam (n) ((let (x 5) (lam (y) ((let (p x) (lam (q r) (add (add (add (add (mul p 100) (mul q 10)) r) y) n))) y))) 7 3))", [1]),
        ("(lam (n) ((let (x 5) (lam (y) ((let (p (add x 1)) (lam (q r) (add (add (add (add (mul p 100) (mul q 10)) r) y) n))) y))) 7 3))", [0]),
    ] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &inputs).unwrap(), eval::apply_term(&s, h, &inputs).unwrap(), "{src}");
        assert_eq!(jit.stats.compiled, 1, "{src}: {:?}", jit.stats);
    }
}

#[test]
fn a_rec_partial_application_with_a_failing_argument_agrees_with_eval() {
    // The JIT traps where eval says `DivisionError` (`proof/tests/gate.rs#applies_like_eval`): both fail, or both agree.
    // The x-chain evaluates the argument once, before the closure is made.
    let mut s = TermStore::new();
    let src = crate::testing::test_corpus::expand_shorthand("(lam (z) (let (g (R2 (div 10 z))) (g 1)))");
    let h = source(&mut s, &src);
    let mut jit = JitEngine::new();
    for z in [0, 2] {
        let got = jit.apply(&s, h, &[z]);
        let want = eval::apply_term(&s, h, &[z]);
        assert!(got == want || (got.is_err() && want.is_err()), "z = {z}: {got:?} vs {want:?}");
    }
    assert_eq!(jit.stats.compiled, 1, "{:?}", jit.stats);
}
