//! The Wasm stack limit follows the thread the engine was built on (`JitEngine::new`): a compiled
//! non-tail recursion reaches the depth `eval` does on a `CHECK_STACK` thread, a diverging one still
//! traps, and a call from a thread with less room than the limit is the interpreter's, with nothing cached.

use super::*;
use crate::lang::term::TermStore;
use tatic_kernel::CHECK_STACK;

const SELF_CALL: &str = "(rec f (n) (if (le n 0) 0 (add 1 (f (sub n 1)))))";

fn on_big_thread<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new().stack_size(CHECK_STACK).spawn(f).unwrap().join().unwrap()
}

#[test]
fn a_non_tail_self_recursion_reaches_eval_depth_on_a_check_stack_thread() {
    on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        let mut jit = JitEngine::new();
        let n = 200_000i64;
        assert_eq!(jit.apply(&s, h, &[n]), Ok(n));
        assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0));
        assert_eq!(eval::apply_term(&s, h, &[n]), Ok(n));
    });
}

/// A tail call through a closure that may be the caller takes no frame: the continuation `(lam (r) (k (add r 1)))` calls
/// `k`, whose class holds it, in tail position, and the guard ahead of the `call_indirect` makes the own case the loop's
/// jump (`lower_wat.rs`, `Dispatch::without`). Without the guard this trapped at about 2.8 million levels.
#[test]
fn a_tail_closure_call_that_may_be_the_caller_takes_no_frame() {
    on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, "(lam (x) ((rec f (n k) (if (le n 0) (k 0) (f (sub n 1) (lam (r) (k (add r 1)))))) x (lam (r) r)))");
        let mut jit = JitEngine::new();
        let n = 10_000_000i64;
        assert_eq!(jit.apply(&s, h, &[n]), Ok(n));
        assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0));
    });
}

/// The guard on a call that is not a tail call: the continuations call `k`, whose class holds them, under an `add`, at one
/// site and at two. The own case is then a real `call`, and the answers are the interpreter's.
#[test]
fn a_guarded_closure_call_under_an_operator_answers_as_the_interpreter() {
    on_big_thread(|| {
        for (src, want) in [
            ("(lam (x) ((rec f (n k) (if (le n 0) (k 0) (f (sub n 1) (lam (r) (add 1 (k r)))))) x (lam (r) r)))", 1000),
            ("(lam (x) ((rec f (n k) (if (le n 0) (k 0) (f (sub n 1) (lam (r) (if (lt r 7) (add 1 (k r)) (add 2 (k r))))))) x (lam (r) r)))", 1000),
        ] {
            let mut s = TermStore::new();
            let h = crate::support::samples::source(&mut s, src);
            let mut jit = JitEngine::new();
            assert_eq!(jit.apply(&s, h, &[1000]), Ok(want), "{src}");
            assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0), "{src}");
        }
    });
}

/// The guard at a site with several arguments, which each continuation passes on in another order: a tail site (the
/// loop jump sets every parameter) at two arguments and at three, and a site under an `add` (a real `call`).
#[test]
fn a_guarded_closure_call_with_several_arguments_answers_as_the_interpreter() {
    on_big_thread(|| {
        for src in [
            "(lam (x) ((rec f (n k) (if (le n 0) (k 0 5) (f (sub n 1) (lam (a b) (k b (add a 1)))))) x (lam (a b) (sub a b))))",
            "(lam (x) ((rec f (n k) (if (le n 0) (k 0 5 9) (f (sub n 1) (lam (a b c) (k c a (add b 1)))))) x (lam (a b c) (sub a (sub b c)))))",
            "(lam (x) ((rec f (n k) (if (le n 0) (k 0 5) (f (sub n 1) (lam (a b) (add 1 (k b (add a 1))))))) x (lam (a b) (sub a b))))",
        ] {
            let mut s = TermStore::new();
            let h = crate::support::samples::source(&mut s, src);
            let mut jit = JitEngine::new();
            for n in [0, 1, 2, 3, 7, 1000] {
                let want = crate::lang::eval::apply_term(&s, h, &[n]);
                assert!(want.is_ok(), "{src} at {n}");
                assert_eq!(jit.apply(&s, h, &[n]), want, "{src} at {n}");
            }
            assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0), "{src}");
        }
    });
}

/// Regression pin: a diverging compiled recursion is still a `Trap`, not a process abort. It asserts no time bound.
#[test]
fn a_diverging_non_tail_recursion_still_traps() {
    on_big_thread(|| {
        let mut s = TermStore::new();
        // diverges only at n = 987654, so the verification samples (which `eval` would not survive) terminate
        let h = crate::support::samples::source(&mut s, "(rec f (n) (if (le n 987653) 0 (if (le n 987654) (add 1 (f n)) 0)))");
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[5]), Ok(0));
        assert_eq!(jit.stats.compiled, 1);
        assert_eq!(jit.apply(&s, h, &[987654]), Err(EvalError::Trap));
    });
}

#[test]
fn an_installed_entry_is_not_entered_from_a_small_thread() {
    let (mut jit, s, h) = on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[10]), Ok(10));
        assert_eq!((jit.stats.compiled, jit.stats.cache_hits, jit.stats.interpreted), (1, 1, 0));
        (jit, s, h)
    });
    let (jit, r) = on_small_thread(move || {
        let r = jit.apply(&s, h, &[10]);
        (jit, r)
    });
    assert_eq!(r, Ok(10));
    assert_eq!((jit.stats.compiled, jit.stats.cache_hits, jit.stats.interpreted), (1, 1, 1));
}

#[test]
fn a_default_thread_still_answers_a_shallow_call() {
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, SELF_CALL);
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[100]), Ok(100));
}

fn on_small_thread<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new().stack_size(1 << 20).spawn(f).unwrap().join().unwrap()
}

#[test]
fn a_first_call_from_a_small_thread_is_interpreted_and_caches_nothing() {
    let (mut jit, s, h) = on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        (JitEngine::new(), s, h)
    });
    let (mut jit, s, r) = on_small_thread(move || {
        let r = jit.apply(&s, h, &[10]);
        (jit, s, r)
    });
    assert_eq!(r, Ok(10));
    assert_eq!((jit.stats.compiled, jit.stats.interpreted, jit.stats.verification_failures), (0, 1, 0));
    on_big_thread(move || {
        assert_eq!(jit.apply(&s, h, &[10]), Ok(10));
        assert_eq!((jit.stats.compiled, jit.stats.interpreted, jit.stats.verification_failures), (1, 1, 0));
    });
}

#[test]
fn an_engine_built_on_a_small_thread_answers_a_shallow_call_there() {
    on_small_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[10]), Ok(10));
        assert_eq!(jit.stats.compiled, 1);
    });
}
