# Benchmarks

`crates/tatic/benches/` has one [criterion](https://docs.rs/criterion) suite (`cargo
bench`, or `cargo bench --bench execution`). A second, `proofs.rs`, timed the model provers' kernel proofs; it was
deleted with them in the commit `proof: delete the model provers`, and its numbers are in `git show 3871cf3^:docs/benchmarks.md`:

- `execution.rs` — interpreter vs. JIT, cold (compile + verify) vs. warm
  (cache hit), for a non-tail-recursive term (naive `fib`), a
  tail-recursive one (`gcd`, compiled to a loop), and straight-line
  `factorial`. Shows both the steady-state speedup and how much of it the
  one-time compile+verify cost eats into — `fib`'s cold-compile cost
  includes building its (two-self-call) kernel proof (the number below was measured when the model prover built it; the gate builds
  it now and has not been re-timed here). That number,
  29 ms, idle, on 2026-09-25, also included 3 concrete instances of the
  theorem, which the JIT no longer builds (`docs/related-work/` §73; it is 12.8 ms at fbc988b, §74, and 6.1 ms once `verify`
  stopped interpreting `fib(20)`, §71; it was about 140 ms
  before `subst_top` substituted in one pass, `docs/related-work/` §53; ~15ms with
  no kernel proof involved at all); the warm (cached) case is unaffected
  either way, since none of this runs again for a hash already in the cache.
  Also `capturing_closure_loop` — a tail-recursive term that creates and
  immediately calls a fresh capturing closure every iteration, isolating
  the closure-conversion path's own cost (the bump allocator, not
  `call_indirect`'s unpacking). Building this benchmark surfaced a real
  bug, not just a number: warmed up, it ballooned to several GB and never
  finished within criterion's default sample window, because the bump
  allocator's pointer was never being reset between the many separate
  calls this cache makes to one compiled instance (`needs_hp_reset` in `crates/tatic/src/jit.rs`) — fixed, and now warm calls (20,000 iterations each) run at
  ~87µs total with memory staying bounded regardless of call count
  (about 7µs since closure specialisation, `docs/related-work/` §37).
  Also `partial_application_loop`, a literal lambda partially applied each iteration, which compiles curried since s3,
  2026-11-19 (history: `git show 62cdcc4:docs/benchmarks.md`). Also `closure_typed_loop_carried_parameter_loop` — the
  opposite shape from `capturing_closure_loop`: a closure-typed
  *parameter* (`inc`, non-capturing) threaded through every iteration and
  called via `call_indirect` each time, rather than a fresh closure
  created per iteration, isolating `call_indirect`'s own unpacking cost
  from closure-conversion's allocation cost. On this machine, warm calls
  (same 20,000 iterations) run at ~56µs, cheaper than either loop above (no
  environment to build at all, every iteration). The self-recursive function itself
  has a closure-typed loop-carried parameter; since a `Clo`-typed parameter can't be
  supplied through `jit.apply`'s plain-`i64` args from the outside, the
  benchmark itself bakes an initial closure in and calls through a
  wrapper, and `is_kernel_verified` on that wrapped term at its count is the gate's
  verdict (`proven.md`).
