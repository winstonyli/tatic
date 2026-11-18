//! Interpreter vs JIT: how much the compile-once, verify-once, cache
//! discipline in `jit.rs` actually buys over `eval.rs`'s tree-walking
//! interpreter, and what the one-time compile+verify cost looks like
//! relative to a cached call.

use criterion::{criterion_group, criterion_main, black_box, BatchSize, Criterion};

use tatic::lang::eval;
use tatic::jit::JitEngine;
use tatic::support::samples;
use tatic::lang::term::{Hash, TermStore};

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Warm `jit`'s cache on `h` once, outside the timed loop, and fail the
/// run if what got cached is not the path the group's `jit_warm_cache_hit`
/// bar claims to measure. The installation gate (`docs/related-work/` 29) can
/// turn a compiled term into an interpreted one with nothing here noticing
/// -- the bar keeps reporting a number, just a different one -- which is
/// how `inconsistent_arity_loop_carried_parameter_loop`'s bar changed
/// meaning unseen (`docs/related-work/` 30). Each group states the path it
/// expects, so a change to the gate or a proof budget breaks the run
/// instead.
fn warm(jit: &mut JitEngine, store: &TermStore, h: Hash, args: &[i64], expect_compiled: bool) {
    jit.apply(store, h, args).unwrap();
    assert_eq!(
        jit.stats.compiled == 1,
        expect_compiled,
        "the cached path is not the one this group's jit_warm_cache_hit bar measures: {:?}",
        jit.stats
    );
}

fn fib_30(c: &mut Criterion) {
    let mut group = c.benchmark_group("fib_30_non_tail_recursion");

    let mut store = TermStore::new();
    let h = samples::fib(&mut store);

    // Naive exponential fib(30) is ~700ms interpreted -- a handful of
    // samples is enough to see the shape without an unreasonably slow run.
    group.sample_size(10);
    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&[30])).unwrap())
    });

    group.sample_size(100);
    group.bench_function("jit_cold_compile_and_verify", |b| {
        b.iter_batched(
            || {
                let mut store = TermStore::new();
                let h = samples::fib(&mut store);
                (store, h, JitEngine::new())
            },
            |(store, h, mut jit)| jit.apply(&store, h, black_box(&[30])).unwrap(),
            BatchSize::SmallInput,
        )
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &[30], true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&[30])).unwrap())
    });

    group.finish();
}

fn gcd_large(c: &mut Criterion) {
    let mut group = c.benchmark_group("gcd_tail_recursion_to_loop");

    let mut store = TermStore::new();
    let h = samples::gcd(&mut store);
    let args: [i64; 2] = [1_000_000_007, 998_244_353]; // large coprime pair, many Euclidean steps

    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&args)).unwrap())
    });

    group.bench_function("jit_cold_compile_and_verify", |b| {
        b.iter_batched(
            || {
                let mut store = TermStore::new();
                let h = samples::gcd(&mut store);
                (store, h, JitEngine::new())
            },
            |(store, h, mut jit)| jit.apply(&store, h, black_box(&args)).unwrap(),
            BatchSize::SmallInput,
        )
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &args, true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&args)).unwrap())
    });

    group.finish();
}

fn factorial_10(c: &mut Criterion) {
    let mut group = c.benchmark_group("factorial_10");

    let mut store = TermStore::new();
    let h = samples::factorial(&mut store);

    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&[10])).unwrap())
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &[10], true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&[10])).unwrap())
    });

    group.finish();
}

/// `n*8 + 0 + f(n-1)`: the baseline for the lemma-database rules (`x+0`, `x*2^k`), which would
/// rewrite it. Non-tail recursion, `f(10) = 440`.
fn redundant_arithmetic_10(c: &mut Criterion) {
    let mut group = c.benchmark_group("redundant_arithmetic_10");

    let mut store = TermStore::new();
    let h = samples::redundant_arithmetic_recursion(&mut store);

    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&[10])).unwrap())
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &[10], true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&[10])).unwrap())
    });

    group.finish();
}

fn capturing_closure_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("capturing_closure_loop");

    let mut store = TermStore::new();
    let h = samples::capturing_closure_loop(&mut store);
    // creates+calls 20,000 fresh capturing closures -- eval.rs's own App/If
    // handling is trampolined (see its own module docs) precisely so a
    // depth like this, or much deeper, never risks the native stack; this
    // round number is just enough to make steady-state cost dominate over
    // fixed per-call overhead, not a ceiling.
    let args: [i64; 2] = [20_000, 0];

    group.sample_size(20);
    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&args)).unwrap())
    });

    group.bench_function("jit_cold_compile_and_verify", |b| {
        b.iter_batched(
            || {
                let mut store = TermStore::new();
                let h = samples::capturing_closure_loop(&mut store);
                (store, h, JitEngine::new())
            },
            |(store, h, mut jit)| jit.apply(&store, h, black_box(&args)).unwrap(),
            // Unlike fib_30/gcd_large's cold-compile groups, this one's
            // per-iteration cost is low enough (~2ms) that `SmallInput`
            // batches many full `(TermStore, JitEngine)` setups -- each
            // holding its own `wasmtime::Engine` -- alive simultaneously,
            // ballooning memory. `PerIteration` keeps exactly one alive at
            // a time regardless of how fast the operation is.
            BatchSize::PerIteration,
        )
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &args, true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&args)).unwrap())
    });

    group.finish();
}

fn closure_typed_loop_carried_parameter_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("closure_typed_loop_carried_parameter_loop");

    let mut store = TermStore::new();
    let h = samples::closure_typed_loop_carried_parameter_loop(&mut store, 20_000);
    // The term itself is closed (n, g, x all baked in), so every call
    // passes no arguments.
    let args: [i64; 0] = [];

    group.sample_size(20);
    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&args)).unwrap())
    });

    group.bench_function("jit_cold_compile_and_verify", |b| {
        b.iter_batched(
            || {
                let mut store = TermStore::new();
                let h = samples::closure_typed_loop_carried_parameter_loop(&mut store, 20_000);
                (store, h, JitEngine::new())
            },
            |(store, h, mut jit)| jit.apply(&store, h, black_box(&args)).unwrap(),
            // See capturing_closure_loop's own comment: this group's
            // per-iteration cost is low enough that SmallInput would
            // otherwise keep many full (TermStore, JitEngine) setups
            // alive simultaneously.
            BatchSize::PerIteration,
        )
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &args, true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&args)).unwrap())
    });

    group.finish();
}

fn partial_application_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("partial_application_loop");

    let mut store = TermStore::new();
    let h = samples::partial_application_loop(&mut store);
    // Same depth as capturing_closure_loop, for the same reason -- see its
    // own comment above.
    let args: [i64; 2] = [20_000, 0];

    group.sample_size(20);
    group.bench_function("interpreter", |b| {
        b.iter(|| eval::apply_term(&store, h, black_box(&args)).unwrap())
    });

    group.bench_function("jit_cold_compile_and_verify", |b| {
        b.iter_batched(
            || {
                let mut store = TermStore::new();
                let h = samples::partial_application_loop(&mut store);
                (store, h, JitEngine::new())
            },
            |(store, h, mut jit)| jit.apply(&store, h, black_box(&args)).unwrap(),
            // See capturing_closure_loop's own comment: this group's
            // per-iteration cost is low enough that SmallInput would
            // otherwise keep many full (TermStore, JitEngine) setups
            // alive simultaneously.
            BatchSize::PerIteration,
        )
    });

    let mut jit = JitEngine::new();
    warm(&mut jit, &store, h, &args, true);
    group.bench_function("jit_warm_cache_hit", |b| {
        b.iter(|| jit.apply(&store, h, black_box(&args)).unwrap())
    });

    group.finish();
}

criterion_group!(
    benches,
    fib_30,
    gcd_large,
    factorial_10,
    redundant_arithmetic_10,
    capturing_closure_loop,
    partial_application_loop,
    closure_typed_loop_carried_parameter_loop
);
criterion_main!(benches);
