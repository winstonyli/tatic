//! A `Rec` closure over-applied by fewer arguments than it has arrows (spec D4): the JIT answers like `eval`.
//!
//! The saturated call of each term returns a `Rec` closure value, and the extra arguments leave it short of its
//! arrows, so the `CallUnknown` it reaches has another width than the closure. The width rule declines the module, and
//! curry leaves a `Rec` flat, so none of these installs yet (the `compiled == 0` pins below); C4 flips that.

use crate::jit::JitEngine;
use crate::lang::eval;
use crate::lang::term::TermStore;
use crate::support::samples::source;

/// `jit.apply` equals `eval::apply_term` for every `n` in `0..17` and at 1000, with nothing installed.
fn agrees_with_eval_and_declines(src: &str) {
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let mut jit = JitEngine::new();
    for n in (0..17).chain([1000]) {
        assert_eq!(jit.apply(&s, h, &[n]).unwrap(), eval::apply_term(&s, h, &[n]).unwrap(), "n = {n}");
    }
    // C4 flips this to an install.
    assert_eq!(jit.stats.compiled, 0, "{:?}", jit.stats);
}

#[test]
fn a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_h() {
    agrees_with_eval_and_declines(
        r"\n. if n == 1000 then (\g. g 9) ((\a. (\k. k) (rec f b c = if b <= 0 then c else f (b - 1) (c + a))) (n + 1) 5) else n * 2",
    );
}

#[test]
fn a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_l() {
    agrees_with_eval_and_declines(
        r"\n. if n == 1000 then (\g. g 8 9) ((\a. (\k. k) (rec f b c d = if b <= 0 then c + d else f (b - 1) (c + a) d)) (n + 1) 5) else n * 2",
    );
}

#[test]
fn a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_m() {
    agrees_with_eval_and_declines(
        r"\n. if n == 1000 then (\g. g 9) ((\a. (\k. k) (rec f b c d = if b <= 0 then c + d else f (b - 1) (c + a) d)) (n + 1) 5 6) else n * 2",
    );
}
