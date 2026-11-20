### The curried rows read as unary (s2, 2026-11-18)

s2 lands the spike in "The curried rows read as unary: a spike" with its link checked. `jit/specialise.rs#curry` turns
every non-entry, non-`rec` lambda of two or more binders into the unary `I`-wrapped form and records a reverse trace;
`verify/spec_check.rs` checks that trace back to the term it came from, as it checks the specialiser's. A base that does
not compile is curried and compiled once more (`jit/compile.rs#compile_candidate`, `compile_curried`). Curried dispatch
is deleted: `ir::Dispatch`, the stage chains, `dynamic_apply` and `CompiledFragment.curried` are gone, and
`compile::build` declines a non-unary module that calls a closure at two arities. A multi-arity `rec` closure value is
left to the interpreter at s2 (s3 compiles it: "Partial applications as closures (s3, 2026-11-19)").

**The two rows.** Both are `Accepted` and install (`proof/tests/baseline.rs#VERDICTS` reads 37 / 3 / 0). Their gate
work, from the census golden (run `2026-11-18-s2-golden`), is the spike's to the unit:

| row | build | check | share of the work cap |
|---|---|---|---|
| `inconsistent_arity_runtime_chosen_instance` | 89,972 | 30,737 | 0.058 |
| `inconsistent_arity_capturing_instance` | 68,002 | 25,578 | 0.045 |

**The bench pair.** `samples::mixed_arity_closure_loop` (the old `curried_dispatch_loop`, `(rec f n g x = ..) 150
(\y z. y+z) 0`) installed before s2 only through `kernel_verify`. It now compiles specialised and curried, and the gate
accepts it: `installs=true specialised=true verdict=Accepted` (run `2026-11-18-s2-bench-pair`; pinned by
`jit/tests.rs`, `the_mixed_arity_closure_loop_installs_curried_through_the_gate`). Its bench group went with curried
dispatch.

**The corpus count.** A throwaway instrument (`docs/runs/2026-11-18/patches/s2-corpus-count.patch`, on s2 commit 2)
printed one line per `build` decline and per curry outcome over `cargo test -p tatic` (run `2026-11-18-s2-corpus-count`,
391 tests passing). Distinct hashes per kind:

| line | distinct terms | meaning |
|---|---|---|
| `build` declines (mixed arity, not unary) | 7 | the new refusal |
| curry: none | 692 | the base declined and `curry` returned nothing: no multi-binder lambda below the entry, an open base, one over a cap, or one whose own replay misses the base (s2 declined any base that applied `I`; s3 replaced that guard: "Partial applications as closures (s3, 2026-11-19)") |
| curry: bad | 0 | a trace the checker rejects |
| curry: declined | 1,425 | curried, still out of the fragment |
| curry: compiled | 4 | curried and compiled |

Most of the 2,121 bases that reach the curry are the fuzzers' terms, built to fall outside the fragment; the curry
rescues four bases. Separately, tests pin four terms that install curried (the two rows, the bench pair and
`jit/tests.rs`, `a_specialised_term_that_needs_the_curry_installs`). The two fours are unrelated counts: a term can
reach the curry as both its specialised and its plain base, and the bases were not matched to terms by hash. No trace
was rejected.

**Checks.** The full suite passes (run `2026-11-18-s2-t2-suite`: 464 passed, 0 failed), and so do the release fuzzers
`random_well_typed_modules_agree` (and its `_long` form) and `a_trace_the_checker_rejects_falls_back_to_h_and_is_counted_in_release`
(run `2026-11-18-s2-t2-release`).
