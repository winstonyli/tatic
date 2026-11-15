//! `within_work`: the kernel stops by unwinding once a call has done its budget of `work()` (decision g1, 2026-11-15).

use super::*;

/// Two `n`-long chains `x (x (.. a))` and `x (x (.. b))` that differ only at the bottom, so `def_eq` walks all of them.
fn chains(n: u32) -> (Expr, Expr) {
    let chain = |bottom: Expr| (0..n).fold(bottom, |t, _| app(var(0), t));
    (chain(var(1)), chain(var(2)))
}

/// The work `def_eq` does on `chains(n)` on this thread.
fn query_work(n: u32) -> u64 {
    let (a, b) = chains(n);
    worked(|| assert!(!def_eq(&a, &b)))
}

/// `f` on a fresh thread with `stack` bytes of stack.
fn on_thread<R: Send + 'static>(stack: usize, f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new().stack_size(stack).spawn(f).unwrap().join().unwrap()
}

#[test]
fn a_call_within_its_budget_answers_and_one_over_it_stops() {
    on_thread(64 << 20, || {
        let need = scoped(|| query_work(1000));
        let (a, b) = chains(1000);
        assert_eq!(scoped(|| within_work(need, || def_eq(&a, &b))), Ok(false), "exactly the budget is within it");
        let (a, b) = chains(1000);
        assert_eq!(scoped(|| within_work(need - 1, || def_eq(&a, &b))), Err(OverWork));
        assert_eq!(intern_generation(), 0, "the stop closes the region");
        assert_eq!(scoped(|| query_work(1000)), need, "no limit is left behind, and the count is as on a clean run");
    });
}

/// The innermost budget that runs out answers `OverWork`; an outer one running out first unwinds past the inner call.
#[test]
fn nested_budgets_stop_at_the_one_that_runs_out() {
    on_thread(64 << 20, || {
        let need = scoped(|| query_work(1000));
        let inner_trips = scoped(|| {
            within_work(u64::MAX, || {
                let (a, b) = chains(1000);
                let inner = within_work(need / 2, || def_eq(&a, &b));
                (inner, query_work(10) > 0)
            })
        });
        assert_eq!(inner_trips, Ok((Err(OverWork), true)), "the outer call goes on after the inner stop");
        let outer_trips = scoped(|| {
            within_work(need / 2, || {
                let (a, b) = chains(1000);
                within_work(u64::MAX, || def_eq(&a, &b)).is_ok()
            })
        });
        assert_eq!(outer_trips, Err(OverWork));
        assert_eq!(scoped(|| query_work(1000)), need);
    });
}

#[test]
fn another_panic_passes_through_and_the_limit_is_restored() {
    on_thread(64 << 20, || {
        let need = scoped(|| query_work(1000));
        let r = std::panic::catch_unwind(|| within_work(10, || -> () { std::panic::resume_unwind(Box::new("not a stop")) }));
        assert_eq!(r.unwrap_err().downcast_ref::<&str>(), Some(&"not a stop"));
        assert_eq!(scoped(|| within_work(need, || query_work(1000))), Ok(need), "the 10-unit limit is gone");
    });
}

/// A stop deep in a recursion that has moved onto stack segments (fibers on Windows) unwinds back through them, and the
/// thread's stack bookkeeping is right afterwards: the same deep query then runs to its answer.
#[test]
fn a_stop_inside_a_stack_segment_unwinds_through_it() {
    on_thread(1 << 20, || {
        const DEEP: u32 = 200_000;
        let need = scoped(|| query_work(DEEP));
        let before = segment_switches();
        let (a, b) = chains(DEEP);
        assert_eq!(scoped(|| within_work(need * 3 / 4, || def_eq(&a, &b))), Err(OverWork));
        assert!(segment_switches() > before, "the query crossed onto a segment");
        assert_eq!(intern_generation(), 0);
        assert_eq!(scoped(|| query_work(DEEP)), need);
    });
}

/// What a stop costs to unwind through `k` stack segments (decision j3): `def_eq` on `chains(n)` run whole against the
/// same call stopped one unit before its end, at its deepest point, best of 5 each, on a 1 MB thread (segments) and a
/// `CHECK_STACK` thread. The stopped run's extra time is the unwind less an ordinary return of the same frames. `k` and
/// `k_stopped` are segment entries per run (`segment_switches`), which vary from run to run by a few.
/// Prints `stack depth k k_stopped full_us stopped_us extra_us`; asserts nothing beyond the stop.
#[test]
#[ignore = "timing; run by hand"]
fn time_a_stop_through_stack_segments() {
    fn best(f: &mut dyn FnMut()) -> f64 {
        (0..5).map(|_| { let t = std::time::Instant::now(); f(); t.elapsed().as_secs_f64() * 1e6 }).fold(f64::MAX, f64::min)
    }
    println!("stack depth k k_stopped full_us stopped_us extra_us");
    for (name, stack) in [("1MB", 1usize << 20), ("check", CHECK_STACK)] {
        for depth in [25_000u32, 50_000, 100_000, 200_000, 400_000] {
            let row = on_thread(stack, move || {
                let need = scoped(|| query_work(depth));
                let (a, b) = chains(depth);
                let s0 = segment_switches();
                let full = best(&mut || assert!(!scoped(|| def_eq(&a, &b))));
                let k = (segment_switches() - s0) / 5;
                let s1 = segment_switches();
                let stopped = best(&mut || assert_eq!(scoped(|| within_work(need - 1, || def_eq(&a, &b))), Err(OverWork)));
                let ks = (segment_switches() - s1) / 5;
                format!("{name} {depth} {k} {ks} {full:.0} {stopped:.0} {:.0}", stopped - full)
            });
            println!("{row}");
        }
    }
}
