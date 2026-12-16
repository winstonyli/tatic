### Partial applications as closures (s3, 2026-11-19)

s3 makes every partial application (PAP) compile curried and deletes the machinery that compiled one directly. Both PAP
census rows, `a_pap_of_a_self_recursive_combinator` and `a_pap_of_a_capturing_self_recursive_combinator`, are
`Accepted` and install, and `gate/tests/baseline.rs#VERDICTS` reads 39 / 1 / 0 (the one `NotCovered` row,
`open_redex_probe`, has a free variable by design). Their blockers P, M and N ("What blocks the last NotCovered rows")
all sat in the wrapper; they are gone with it. The spec is
`docs/superpowers/specs/2026-11-18-partial-applications-as-closures-design.md`; this section is the home of its
measurements.

**The decisions.** x1 (2026-11-18): neither the wrapper as a record nor a specialiser that erases a once-used PAP (spike
n2, which left a run-time PAP `NotCovered` and put validity in the specialiser); the certified source rewrite of s2
(`jit/specialise.rs#curry`) makes every under-application an exact call and the checker proves it. a1 (2026-11-18): the
two older gaps of the curry route are fixed first, each in its own commit (D0a, D0b), and a prover panic before them
(D4). a1 (2026-11-19): a bare `Rec` value (k = 0) is expanded too, keeping the `I` that stops `peel` merging binders.
x1 and y1 (2026-11-19): the closure-width rule is on main (`c3ea506`), so s3 adds no width check. e1: the scan skips the
enclosing `rec`'s self-reference at depth > 0 only. f1: the decompile mutation floor is `applied >= 190`, under the 194
mutants that remain. c2: curry debug-asserts the D2 shape of each eta redex.

**What landed**, one commit per task (the suite rows are the task's own, below):

| task | commit | what |
|---|---|---|
| C0 | `9c83b12` | an over-application is typed by the arrows its result has left (`proof/closures.rs#return_type_of`, `proof/denote.rs#denote_closure`) |
| C1 | `4333251` | `Step::Eta` in `verify/spec_check.rs`: `\x1 .. xn. R x1 .. xn` contracts to a literal `Rec` R of n binders that mentions none of them; nothing emitted it yet |
| C2 | `40b5215` | curry replays its own trace and declines exactly when the replay misses `base`, in place of "a base that applies `I`" (D0a) |
| C3 | `8455755` | the closure-call scan follows captures with a binder depth, memoised on (hash, depth) (D0b) |
| C4 | `c6923e0`, `c62b2ab` | curry expands a `Rec` under-application or bare `Rec` and certifies it with `Eta` steps, innermost first; the review round replaced a separate lowering function by `contract` with a `debug_assert!` of the D2 shape (D1) |
| C5 | `5217a44`, `88a1987` | the wrapper, `Node::MakePap`, `Combinator::Pap` and the prover's under-application arm are deleted; `Combinator` collapses to `Func`; tests and goldens restated on curried terms (D3) |

The C5 commit is 428 insertions and 1,404 deletions over 40 files, tests and goldens included. The spike measured the
deletion alone at 579 non-test lines against 96 added, before the width rule. A one-off `rg` over `crates/` and
`scripts/check/` for the deleted names finds nothing; no guard reads comment vocabulary, so none was added.

**The prototype.** Measured in a throwaway worktree rebased onto `6bdf3f8`, as flag-toggled states of one tree, not as
built commits (runs `2026-11-18-s3-*`; the raw folders are the evidence, and the rows of `docs/runs.md` for the spike
were carried over from them at C6, with commits like `2eb0753-dirty` that name states of the deleted worktree). The block
fuzz is `over_application_block_terms_..` per seed: installed / compiles without a proof / does not compile, of 300.

| state | lib failures | `compile_fuzz` | block fuzz |
|---|---|---|---|
| arm kept, C1 to C4 code | 0 | 7 / 7 | 300 / 0 / 0 |
| PAP arm and prover arms off by flag, before the test rewrites | 17 | 6 / 7 | 300 / 0 / 0 |
| D3 deleted, tests applied (C5), D4, the width rule, k = 0 (spike branch `s3-q2` at `9fa48d4`, deleted 2026-11-19; runs `s3-a1-*`) | 0 (392 pass) | 7 / 7 | 300 / 0 / 0 |

- With the arm kept no `BASELINE` or `VERDICTS` row moves: the arm compiles these terms before curry runs. With it off
  exactly the two PAP rows move, every census curry trace checks, no fuzz trace is rejected, and z1's tests pass. The
  block fuzz holds no `Rec` PAP, so its 300 / 0 / 0 is D0a's and D0b's; the expansion is exercised by the two PAP rows
  and its own tests.
- Before D0a, with the arm off and s2's guard kept, 111 of the block fuzz's 300 terms did not compile (97 put an `if` in
  head position, 14 kept `I e` with `e` not a value); with D0a in and D0b out, 220 compiled but got no proof (80
  installed). The minimal D0b case is in the spec's D0b.
- The largest curry trace over every fuzz term is 49 steps and 502 nodes, against `MAX_STEPS` 256 and `MAX_NODES`
  4096. The random-term fuzz, proving `compile_specialised`'s term, gives 255 universal proofs over 1000 seeds, none
  missing, and compiles one seed (703) the arm declined. The curry-trace mutation test
  (`gate/tests/baseline.rs`) prints "curry trace mutants: 144, accepted reorderings: 3"; the prototype's run of it made
  180 mutants and accepted 6.

**The suite rows of the six tasks** (`docs/runs.md`; every run is `cargo test -j 10` with `--no-fail-fast` unless
noted, on the working tree of the task's commit before it was committed, so the recorded commit is its parent, with
`-dirty`). Counts are the sums of the `test result:` lines in each run's `out.log`:

| task | run | packages | passed / failed / ignored |
|---|---|---|---|
| C0 | `2026-11-19-s3-c0-suite` | `tatic`, `tatic-wasm` | 478 / 0 / 16 |
| C1 | `2026-11-19-s3-c1-suite` | `tatic`, `tatic-wasm` | 481 / 0 / 16 |
| C2 | `2026-11-19-s3-c2-suite` | `tatic`, `tatic-wasm` | 482 / 0 / 16 |
| C3 | `2026-11-19-s3-c3-suite` | `tatic`, `tatic-wasm` | 488 / 0 / 16 |
| C4 | `2026-11-19-s3-c4-suite` | `tatic`, `tatic-wasm` | 495 / 0 / 16 |
| C5 | `2026-11-19-s3-c5-suite2` (`-p tatic` only) | `tatic` | 421 / 0 / 12 |
| C5 | `2026-11-19-s3-c5-fix1-suite2` (the passing full run) | `tatic`, `tatic-wasm` | 494 / 0 / 16 |

`2026-11-19-s3-c5-suite` is an earlier `tatic`-only run with the same counts as `suite2`;
`2026-11-19-s3-c5-fix1-suite` exited 101 on a compile error (E0382, a moved value in the lib tests) that was fixed before
`suite2`, so it holds no test result. `cargo bench -p tatic --no-run` builds
(`2026-11-19-s3-c5-bench-build`). The `-p tatic` run has no `tatic-wasm` tests, so 421 does not compare with the
others; the full runs go 495 at C4 to 494 at C5, the deleted wrapper tests against the restated and new ones.

**Width-rule alternatives** (decisions x1 and y1, 2026-11-19; fuzz terms moved from flat to curried, of 3,331): making
every module unary moved 739 terms and grew the WAT 1.71x; one width per module moved 594, 1.67x; the width classes
over flow that `ir::flow_widths_agree` computes moved 97. It is the third that is on main. No run row carries these
counts (a search of `docs/runs.md` and the `2026-11-18-s3-*` `out.log` files finds none); they are quoted from the
spec's C6 Docs bullet, not re-run.

**Parked from this work.** "Curry declines a base its replay cannot reach" (since S3 of the binder grouping, 2026-12-16, "The Rec expansion declines a base that holds its eta redex": the `I` half below is gone) (a base `I (\..)`, or one holding an
expansion's eta redex; the fix is a marker absent from the base) is in `PARKED.md`. "A once-used syntactic PAP of a
literal `rec` as a value" is now `decided against`, and the entry "A multi-arity `rec` closure value" is deleted: D1's
k = 0 expansion compiles it (`jit/tests.rs#a_rec_value_called_at_two_arities_installs_curried`).
