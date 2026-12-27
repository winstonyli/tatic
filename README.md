# tatic

An efficient implementation of an expressive higher-order language where,
once a high-level transformation is *found to be equivalent* to a low-level
sequence of operations on a formalized target machine, that low-level form
is used as a JIT-compiled implementation for future invocations of the same
transformation.

Concretely: terms are content-addressed (hash-consed), so structurally
identical transformations anywhere share one cache entry per call count (the argument count). The first call for
a given term tries to compile it to WebAssembly and JIT it via `wasmtime`
(Cranelift); every later call for that same content hash at the same count skips straight to
the compiled, native-speed path. The compile step is
`compile::compile_specialised`, which compiles the call (the term closed over its arguments, `spec_check::applied`): it first βv-reduces known closures and distributes a call headed by an
`if` into its arms, and folds an operator on two literals and an `if` on a literal, and, in an engine built
with laws (`JitEngine::with_laws`; none by default, and only tests build one), replaces an instance of a law's
left side by its smaller right side
(`specialise.rs`, untrusted) and has an independent checker replay every
step (`spec_check.rs`), and when the checker accepts and the reduced `h'`
compiles, the fragment is built from `h'`, so for it `h' ≡ h` at that count is
certificate-checked rather than kernel-checked (§37 of `docs/related-work/`).
"Found to be equivalent" is not just
asserted — it's checked, in two layers: sample verification against a
reference interpreter, then an actual **kernel-checked proof**, covering
every input, that the compiled and interpreted readings agree. Compiled code
is installed only when both pass; a term without such a proof stays
interpreted.

## Scope

tatic is a research prototype, not a production compiler. The compilable
fragment is small (simply typed `Int -> ... -> Int` terms with closures);
anything else is served by the interpreter. Kernel-checked equivalence proofs
cover only the terms in the proof fragment, and a term runs compiled only
with a proof covering every input (the installation gate, [docs/proven.md](docs/proven.md)). Alongside the JIT, the
repository holds a Church-encoded bit-vector library and a rewrite-rule miner
(`crates/church-bv/src/`), which are research experiments and are
not needed to use the JIT.

## Requirements

- A recent stable Rust toolchain: the crate uses edition 2024, and its
  dependencies declare a minimum of Rust 1.91 (the crate itself declares no
  `rust-version`).
- Development and measurements were done on Windows 11. The Rust code is not
  Windows-specific, but several helper scripts under `scripts/` use bash and
  PowerShell, the gate and timing tool `tools/runs` uses Windows job objects,
  and the recorded timings come from one laptop.

## License and development notes

Licensed under the Apache License, Version 2.0 (see `LICENSE`; copyright 2026
Winston Li).

This project was developed with substantial AI assistance: nearly all
commits carry a `Co-Authored-By: Claude` trailer, and the design notes in `docs/related-work/README.md` were written the
same way. Treat the measurements and proofs as claims to re-run, not as
audited results. The design specs and implementation plans behind the work are
in `docs/superpowers/` (each starts with its `status:`); the experiment scripts
that some commits and `docs/related-work/README.md` refer to (`scripts/experiments/`, gitignored) are
not part of this repository.

## Quick start

```sh
cargo run --release             # runs the demo in crates/tatic/src/bin/demo.rs
cargo run --release --bin repl  # an interactive REPL (crates/tatic/src/bin/repl.rs)
cargo test                      # unit tests across all modules
cargo bench                     # criterion benchmarks (crates/tatic/benches/) -- see docs/benchmarks.md
cargo build --profile sweep -p church-bv  # target/sweep/church-bv.exe: the fat-LTO exe the gate and study scripts take (Cargo.toml)
cargo build --release --manifest-path tools/runs/Cargo.toml  # gates and timings of sweeps (Windows), tools/runs
```

The demo starts by reading a source string in the prefix text (`syntax.rs`) into a term,
then builds a few more example terms by hand (factorial, gcd, a naive
Fibonacci, a non-capturing higher-order term, a genuinely capturing
closure, a straight-line arithmetic function), runs them all through the
JIT, and prints timing plus which ones got a kernel-checked equivalence
proof. (Two capturing-closure terms appear side by side, compiled via
*different* dispatch paths: one reached by over-applying a literal
lambda's saturated-call result, the other by calling a closure-typed
*parameter* — see `lower_wat.rs`'s module docs and `crates/tatic/src/bin/demo.rs`'s comments on
each.)

## Architecture

```
 term.rs -----> eval.rs (reference semantics)
    |               ^
    |               | compared against
    v               |
 compile.rs ---> jit.rs ---> wasmtime (Cranelift JIT)
    |               ^
    |               | additional evidence
    v               |
 gate.rs <----> tatic-kernel (Pi/Sort/Id/Sigma type theory)
```

Files are under `crates/tatic/src/lang/`, `crates/tatic/src/jit/`, `crates/tatic/src/verify/`, `crates/tatic/src/support/` and `crates/tatic/src/testing/`; `jit.rs` and `gate.rs` sit at the top; the kernel is the crate `crates/tatic-kernel`, and the encodings and target machine the proofs read are `crates/tatic-wasm`. Each module's role, the layers and the vocabulary are in [`docs/TOUR.md`](docs/TOUR.md); the type check is `crates/tatic/src/verify/typing.rs`.

## Where to read next

- [`ROADMAP.md`](ROADMAP.md): the goals, and [`PARKED.md`](PARKED.md): the deferred work.
- [`docs/TOUR.md`](docs/TOUR.md): the map of the codebase and its vocabulary.
- [`docs/proven.md`](docs/proven.md): the validation routine, exactly what is proven and what isn't, and the fuzzers.
- [`docs/syntax.md`](docs/syntax.md): the source text, its grammar and the round-trip law. [`docs/design-notes.md`](docs/design-notes.md): why the code is shaped as it is.
- [`docs/benchmarks.md`](docs/benchmarks.md): the criterion benchmarks.
- [`docs/loop-experiment.md`](docs/loop-experiment.md): the rule-mining loop; its findings are in [`docs/tier-cycle/README.md`](docs/tier-cycle/README.md).
- [`docs/related-work/README.md`](docs/related-work/README.md): the survey and the implementation notes, cited by `§`.
