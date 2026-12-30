//! Fuzzes `tatic-kernel`'s own type-checker directly: random, mostly
//! ill-typed (and sometimes genuinely malformed -- out-of-range `Var`
//! indices, a universe level at `u32::MAX`, mismatched `Pi`/`Lam`
//! domains) `Expr` trees, confirming `infer`/`check`/`typecheck` only
//! ever return `Ok` or `Err`, never panic. The generator also emits
//! `Const`s -- some naming an entry in a small environment `globals()`
//! builds below, some past it (including its own deliberately open last
//! entry) -- checked with `infer_in`/`check_in` against that environment.
//!
//! This is a different property from `compile_fuzz.rs`'s own semantic
//! fuzzing, which feeds `jit::JitEngine`/`eval::apply_term` `Term`s and
//! compares the two, and never builds a kernel `Expr` of its own. Here
//! there is no well-typedness discipline at all: most generated trees are simply
//! rejected with an ordinary `Err`, which is the expected, uninteresting
//! outcome on almost every trial. The only property under test is that
//! the type-checker itself never panics while getting there -- a
//! robustness guarantee for a kernel meant to reject bad proofs cleanly,
//! not crash the process trying.
//!
//! Deterministic (the same tiny splitmix64 PRNG `compile_fuzz.rs` uses),
//! seed-scanned, bounded generation depth (`MAX_DEPTH`) so a failure is a
//! genuine kernel bug, not just the generator building an implausibly
//! deep tree.

mod common;

use common::gen_expr;
use tatic_kernel::{self as kernel, Expr};
use tatic_rng::SplitMix64 as Rng;

const MAX_DEPTH: u32 = 6;
const GLOBALS: u32 = 4;

/// A small environment for the generated `Const`s: `A : Type0`, `a : A`,
/// `f : A -> A`, and one deliberately open entry (`#3`), which the kernel
/// must reject when a `Const` uses it.
fn globals() -> kernel::Globals {
    let mut g = kernel::Globals::new();
    g.push_back(kernel::persist(kernel::sort(0)));
    g.push_back(kernel::persist(kernel::mk(kernel::Node::Const(0))));
    g.push_back(kernel::persist(kernel::arrow(kernel::mk(kernel::Node::Const(0)), kernel::mk(kernel::Node::Const(0)))));
    g.push_back(kernel::persist(kernel::var(0)));
    g
}

/// A leaf `Expr`: a `Var` (sometimes genuinely in `scope`, sometimes
/// deliberately at or past its edge, sometimes wildly out of range), a
/// `Sort` (occasionally `u32::MAX`, exercising the exact overflow this
/// fuzzer's own first run caught -- see `tatic-kernel`'s own
/// `a_maximal_universe_level_is_a_clean_type_error_not_an_overflow_panic`),
/// a `Const` (in `globals()`'s range, or just past it, including its own
/// open last entry).
fn gen_leaf(rng: &mut Rng, scope: u32) -> Expr {
    match rng.below(5) {
        0 if scope > 0 => kernel::var(rng.below(scope)),
        0 | 1 => kernel::var(rng.below(scope.max(1) + 3)), // in range, or just past it
        2 => kernel::var(rng.below(1000)), // almost always wildly unbound
        3 => {
            if rng.below(20) == 0 {
                kernel::sort(u32::MAX)
            } else {
                kernel::sort(rng.below(4))
            }
        }
        _ => kernel::mk(kernel::Node::Const(rng.below(GLOBALS + 2))), // in range, or just past it
    }
}

#[test]
fn kernel_typecheck_never_panics_on_random_expr_trees() {
    const SEEDS: u64 = 5000;
    let g = globals();
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0xF00D_BABE_u64 ^ seed);
        let e = gen_expr(&mut rng, 0, MAX_DEPTH, &gen_leaf);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| kernel::typecheck(&e)));
        assert!(result.is_ok(), "kernel::typecheck panicked on seed={seed}: {e:?}");
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| kernel::infer_in(&g, &kernel::Ctx::new(), &e)));
        assert!(result.is_ok(), "kernel::infer_in panicked on seed={seed}: {e:?}");
    }
}

/// `check`'s own top-level `Lam`-against-`Pi` special case (checking the
/// lambda's body one binder deeper, against the `Pi`'s codomain) is a
/// distinct code path from anything `infer`'s own `Lam` case exercises
/// (which never calls `check` against an externally-supplied expected
/// type at all) -- `kernel_typecheck_never_panics_on_random_expr_trees`
/// above, built entirely on `typecheck` (an `infer` call at the root),
/// never reaches it. Fuzzed directly here instead: an independently
/// generated `Lam` checked against an independently generated `Pi`, so
/// domain mismatches and deeper structural mismatches are both common.
#[test]
fn kernel_check_never_panics_on_random_lambda_against_random_pi() {
    const SEEDS: u64 = 5000;
    let g = globals();
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0xFEED_FACE_u64 ^ seed);
        let dom = gen_expr(&mut rng, 0, MAX_DEPTH, &gen_leaf);
        let body = gen_expr(&mut rng, 1, MAX_DEPTH, &gen_leaf);
        let e = kernel::lam(dom, body);
        let expected_dom = gen_expr(&mut rng, 0, MAX_DEPTH, &gen_leaf);
        let expected_cod = gen_expr(&mut rng, 1, MAX_DEPTH, &gen_leaf);
        let expected = kernel::pi(expected_dom, expected_cod);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| kernel::check(&kernel::Ctx::new(), &e, &expected)));
        assert!(result.is_ok(), "kernel::check panicked on seed={seed}: e={e:?} expected={expected:?}");
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| kernel::check_in(&g, &kernel::Ctx::new(), &e, &expected)));
        assert!(result.is_ok(), "kernel::check_in panicked on seed={seed}: e={e:?} expected={expected:?}");
    }
}
