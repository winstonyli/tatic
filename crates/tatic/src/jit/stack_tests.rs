//! The Wasm stack limit follows the thread the engine was built on (`JitEngine::new`): a compiled
//! non-tail recursion reaches the depth `eval` does on a `CHECK_STACK` thread, a diverging one still
//! traps, and a call from a thread with less room than the limit runs compiled too: directly at the floor limit and
//! again on wasmtime's fiber when that overflows, or on the fiber alone from a thread too small for the floor limit.

use super::*;
use crate::lang::term::TermStore;
use tatic_kernel::CHECK_STACK;

const SELF_CALL: &str = "(rec f (n) (if (le n 0) 0 (add 1 (f (sub n 1)))))";
/// Diverges only at n = 987654, so the verification samples (which `eval` would not survive) terminate.
const DIVERGES_AT_987654: &str = "(rec f (n) (if (le n 987653) 0 (if (le n 987654) (add 1 (f n)) 0)))";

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
        let h = crate::support::samples::source(&mut s, DIVERGES_AT_987654);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[5]), Ok(0));
        assert_eq!(jit.stats.compiled, 1);
        assert_eq!(jit.apply(&s, h, &[987654]), Err(EvalError::Trap));
    });
}

#[test]
fn an_installed_entry_runs_compiled_from_a_small_thread() {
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
    assert_eq!((jit.stats.compiled, jit.stats.cache_hits, jit.stats.interpreted, jit.stats.reruns), (1, 2, 0, 0));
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

/// Runs `f` with under `below` bytes of stack left, by recursing down to it: a spawned thread may be given more stack
/// than it asked for (glibc hands a new thread the stack of a finished one), so a size alone does not make it short.
#[inline(never)]
fn with_room_under<R>(below: usize, f: impl FnOnce() -> R) -> R {
    if stacker::remaining_stack().is_none_or(|room| room < below) {
        return f();
    }
    let pad = [0u8; 8192];
    let r = with_room_under(below, f);
    std::hint::black_box(&pad);
    r
}

/// A thread without room for the floor limit and its margin (768 KiB).
fn on_tiny_thread<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    on_small_thread(|| with_room_under(600 * 1024, f))
}

/// The engine's limit, not the calling thread's stack, decides the depth a call reaches: past the floor limit the call
/// is run again on the fiber, a diverging one traps there, and the entry answers afterwards.
#[test]
fn a_call_past_the_floor_limit_from_a_small_thread_is_run_again_and_answers() {
    for (src, deep, diverges) in [(SELF_CALL, 200_000i64, false), (DIVERGES_AT_987654, 987_654, true)] {
        let want = move || if diverges { Err(EvalError::Trap) } else { Ok(deep) };
        let (mut jit, s, h, shallow) = on_big_thread(move || {
            let mut s = TermStore::new();
            let h = crate::support::samples::source(&mut s, src);
            let mut jit = JitEngine::new();
            let shallow = jit.apply(&s, h, &[5]);
            assert_eq!((jit.apply(&s, h, &[deep]), jit.stats.reruns), (want(), 0));
            (jit, s, h, shallow)
        });
        let jit = on_small_thread(move || {
            assert!(matches!(jit.room(), Room::Small));
            assert_eq!(jit.apply(&s, h, &[5]), shallow);
            assert_eq!(jit.stats.reruns, 0, "a shallow call stays on the small instance");
            assert_eq!(jit.apply(&s, h, &[deep]), want());
            assert_eq!(jit.stats.reruns, 1);
            assert_eq!(jit.apply(&s, h, &[5]), shallow);
            jit
        });
        assert_eq!((jit.stats.compiled, jit.stats.interpreted, jit.stats.reruns), (1, 0, 1));
    }
}

/// A thread too small for the floor limit enters on the fiber: a depth that would overflow its own stack answers, and
/// a diverging call traps. An engine at the floor limit, whose two limits are one, does the same there.
#[test]
fn a_thread_too_small_for_the_floor_limit_calls_on_the_fiber() {
    let (mut jit, s, h, d) = on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        let d = crate::support::samples::source(&mut s, DIVERGES_AT_987654);
        let mut jit = JitEngine::new();
        assert_eq!((jit.apply(&s, h, &[10]), jit.apply(&s, d, &[5])), (Ok(10), Ok(0)));
        (jit, s, h, d)
    });
    let jit = on_tiny_thread(move || {
        assert!(matches!(jit.room(), Room::Fiber));
        assert_eq!(jit.apply(&s, h, &[10]), Ok(10));
        assert_eq!(jit.apply(&s, h, &[200_000]), Ok(200_000));
        assert_eq!(jit.apply(&s, d, &[987_654]), Err(EvalError::Trap));
        assert_eq!(jit.apply(&s, h, &[10]), Ok(10));
        jit
    });
    assert_eq!((jit.stats.compiled, jit.stats.interpreted, jit.stats.reruns), (2, 0, 0));
    let (mut floor, s, h) = on_small_thread(|| with_room_under(900 * 1024, || {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        let mut floor = JitEngine::new();
        assert_eq!(floor.wasm_stack, MIN_WASM_STACK);
        assert!(matches!(floor.room(), Room::Large));
        assert_eq!(floor.apply(&s, h, &[10]), Ok(10));
        (floor, s, h)
    }));
    on_tiny_thread(move || {
        assert!(matches!(floor.room(), Room::Fiber));
        assert_eq!(floor.apply(&s, h, &[10]), Ok(10));
        assert_eq!(floor.apply(&s, h, &[200_000]), Err(EvalError::Trap), "the floor limit is this engine's limit");
        assert_eq!(floor.stats.reruns, 0);
    });
}

#[test]
fn a_first_call_from_a_small_thread_compiles_and_installs_there() {
    let (mut jit, s, h) = on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, SELF_CALL);
        (JitEngine::new(), s, h)
    });
    let (mut jit, s, r) = on_small_thread(move || {
        assert!(matches!(jit.room(), Room::Small));
        let r = jit.apply(&s, h, &[10]);
        (jit, s, r)
    });
    assert_eq!(r, Ok(10));
    assert_eq!((jit.stats.compiled, jit.stats.interpreted, jit.stats.verification_failures), (1, 0, 0));
    on_big_thread(move || {
        assert_eq!(jit.apply(&s, h, &[200_000]), Ok(200_000));
        assert_eq!((jit.stats.compiled, jit.stats.cache_hits, jit.stats.interpreted, jit.stats.reruns), (1, 2, 0, 0));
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

/// A term's first call installs it with a checking thread's room, whatever the caller's stack: a sample of `verify`
/// recurses 3600 levels in `eval` here, more than the calling thread holds.
#[test]
fn a_first_call_from_a_tiny_thread_installs_a_term_that_is_deep_on_a_sample() {
    let (mut jit, s, h) = on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, "(lam (x) ((rec f (n) (if (le n 0) 0 (add 1 (f (sub n 1))))) (mul x 300)))");
        (JitEngine::new(), s, h)
    });
    on_tiny_thread(move || {
        assert_eq!(jit.apply(&s, h, &[0]), Ok(0));
        assert_eq!(jit.apply(&s, h, &[2]), Ok(600));
        assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0), "{:?}", jit.stats);
    });
}
