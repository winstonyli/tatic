//! The allocator's declared maximum at term level (`print::emit_allocator`: 65535 pages, a trap in place of a wrapped
//! pointer). Each term carries a closure made in every loop iteration, so the heap grows with the call's argument; past the
//! maximum the call is `Err(Trap)`, never a wrong value. Each ignored test commits up to 4 GiB and runs seconds to minutes: run
//! them on any change to `emit_allocator` (`cargo test -p tatic --lib memory_cap -- --ignored`).

use super::*;
use crate::lang::term::TermStore;
use tatic_kernel::CHECK_STACK;

/// `h` carried to the next iteration: a capturing closure of 8 bytes an iteration (the record holds `i`).
const T4: &str = "(lam (x) ((rec loop (i g h acc) (if (le i 0) acc (loop (sub i 1) g (lam (a) (add i a)) (add acc (add (g i) (h 1)))))) x (lam (a) (add x a)) (lam (a) a) 0))";
/// The same capturing `i` and `x`: 16 bytes an iteration.
const T5: &str = "(lam (x) ((rec loop (i g h acc) (if (le i 0) acc (loop (sub i 1) g (lam (a) (add i (add x a))) (add acc (add (g i) (h 1)))))) x (lam (a) (add x a)) (lam (a) a) 0))";

/// Closed forms (`docs/runs/2026-12-21/scripts/v1_check.py`).
fn f4(d: i64) -> i64 {
    2 * d * d + 2 * d - 1
}
fn f5(d: i64) -> i64 {
    d * d + d * (d + 1) / 2 + 1 + (d - 1) * d + (d - 1) * d / 2 + 2 * (d - 1)
}

fn on_big_thread<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new().stack_size(CHECK_STACK).spawn(f).unwrap().join().unwrap()
}

/// 8 bytes an iteration against 65535 pages (4294901760 bytes): `8 (d + 1)` bytes fit up to d = 536862719.
#[test]
#[ignore = "commits 4 GiB, minutes; run on any change to emit_allocator"]
fn an_eight_byte_a_level_loop_answers_to_the_maximum_and_traps_past_it() {
    on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, T4);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[3]), Ok(f4(3)));
        assert_eq!(jit.stats.compiled, 1);
        assert_eq!(jit.apply(&s, h, &[536_862_719]), Ok(576_443_159_177_871_359));
        assert_eq!(jit.apply(&s, h, &[536_862_720]), Err(EvalError::Trap));
        // the cached instance holds 65535 pages and `hp` is reset: a small call after a trap answers rightly
        assert_eq!(jit.apply(&s, h, &[1000]), Ok(f4(1000)));
        assert_eq!(jit.apply(&s, h, &[1 << 29]), Err(EvalError::Trap));
        assert_eq!(jit.apply(&s, h, &[7]), Ok(f4(7)));
    });
}

/// 16 bytes an iteration: `8 + 16 d` bytes fit up to d = 268431359.
#[test]
#[ignore = "commits 4 GiB, minutes; run on any change to emit_allocator"]
fn a_sixteen_byte_a_level_loop_answers_to_the_maximum_and_traps_past_it() {
    on_big_thread(|| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, T5);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[3]), Ok(f5(3)));
        assert_eq!(jit.apply(&s, h, &[268_431_359]), Ok(f5(268_431_359)));
        assert_eq!(jit.apply(&s, h, &[268_431_360]), Err(EvalError::Trap));
        assert_eq!(jit.apply(&s, h, &[100]), Ok(f5(100)));
    });
}
