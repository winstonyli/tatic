---
status: active
---

# Binder grouping in the reading: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: superpowers:subagent-driven-development or superpowers:executing-plans.
> Steps use checkbox (`- [ ]`) syntax. A step marked **STOP** ends the run until the user chooses.

**Goal:** The gate's reading (`gate/reach.rs#closures`) decides how adjacent binders group into functions, each
position's count and captures and each closure call's form; the builder and the gate take them from `Positions` and
`Reach::nested`. The curry's identity `I` stops being inserted (S3, if its loss count passes).

**Architecture:** the spec's Landing: S1 counts and captures by position (neutral); S2 the scan, solver, per-site
forms, `sites_agree`, marks and their consumers (no tip between its commits), then u1; S3 `curry` is the `Rec` expansion
alone. Entry gates before S2 and S3 stop for the user on failure.

**Tech stack:** Rust (crates `tatic`, `tatic-wasm`), `~/.claude/runs/run.ps1` for every run over about a minute,
Python 3 (`python -P f.py < /dev/null`) only for comparing saved outputs.

**Spec (binding):** `docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`, approved 2026-12-14
with u1. Cited below as "spec, <section>". Findings: `docs/tier-cycle/`, "The fold step (2026-12-11)", cited by block.

## Global Constraints

- `<prelude>` is `cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export
  CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"`. A throwaway worktree `W-<name>` is
  `.claude/worktrees/grouping-<name>` (`git worktree add --detach`), with target dir `tatic-grouping-<name>`; it is
  removed with its target dir when its task ends. `run.ps1` writes its `docs/runs.md` rows into that worktree: before
  a throwaway worktree is moved or removed, and before a STOP cites its run ids, copy its new rows into the main
  tree's `docs/runs.md` (fix the commit cell) and commit them there. `W-probe` is moved between commits (the patch
  re-applied) and, with `W-spike` and `W-arms`, lives until Task 15, or until the user declines S3 (then all three are
  removed); it also hosts Task 11 Step 3, Task 12 and the S3 replays and probe. Only saved outputs are kept.
- Durations: a lib or full suite ran 2 to 2.5 minutes warm (`2026-12-13-m3-final-suite2`, `-o5-suite`); no cold
  build, replay, fuzz, oracle or sweep is recorded. Task 0 records each; a run over twice its time is a stall.
- Targeted tests per edit: `cargo test -p tatic -j 8 --lib -- <filter>` (seconds). The lib suite, `tatic-wasm`,
  `golden_wat`, `compile_fuzz`, the census replays, the oracle and the probe run at stage end only, each through
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind <kind> -Name grouping-<name> -Affinity CFF
  -Command '<cmd>'` (cargo with `-j 8`; memory-capped; row in `docs/runs.md`; not timed). The first build in
  each fresh target dir, and any build in a throwaway worktree, is a `-Kind probe` run too; check
  `(Get-PSDrive C).Free/1GB` (stop under 5) before creating each.
- Line endings differ per file: read the `w/` column of `git ls-files --eol <path>` before editing; a new file takes
  its source's ending. Edit with the Edit tool; never `sed -i`, never `cargo fmt`. Python never reads stdin.
- Before each commit: `bash scripts/check/all.sh` (size 1000 lines per `.rs`, inline tests under 300, tour, cites,
  front matter), then `git add <explicit paths>` and `git diff --cached --stat`. Messages end with the
  attribution line the session gives. Never push, tag or bump.
- A patch hunk is ported, not pasted: the patches sit on 91c20bbf; `gate/reach.rs`, `gate/tests/gate_reach.rs` and
  `jit/shape.rs` moved in f01d9d57 and d8f0cb7f: rebase them by hand.
- No scaffolding lands (list C). Each stage's last task greps `crates/` for it.
- Every **STOP** writes its counts into the spec (Checks) and a run record, and commits both, before asking.

## End-state fit

Spec, End-state fit, is the table. The plan's own rows (target; replaces; deletes):
- `gate/tests/gate_shapes.rs`: the `SHAPES` tests, split from `gate_reach.rs` (Task 6); nothing deleted.
- `#[cfg(test)] closures_unkinded` in `reach.rs`: the one test-only knob; replaces the spikes' `KINDS_OFF` and `kf`.
- `compile_expanded`, `expand_recs` (Task 15): replace `compile_curried`, `curry`. `shape.rs#classify` (Task 11): the
  head count; deletes `parse`'s local `want` and the walk's `min`.

## Lists the spec says are written with the plan

### A. Hunk map (read from the patches' hunk headers; `+N` is the hunk's start line in the patch)

k4 (`docs/runs/2026-12-13/patches/k4-scan-hardened.patch`):
- **S1** (`peel_at` and `captures` come from q4 and s1): `gate.rs` `+51` (import, minus `free_vars`), `+165`
  (`source_fn`'s `peel_at` line; its `nested` parameter is S2), `+139` (only `captures(rd, pos)`; its `want` check is
  S2), `+194`/`+209` (`width_check` with `&Positions`); `jit/compile.rs` `+1779`, `+1809` (`peel_at` in
  `build_unchecked` only); `reach.rs` `+356` (`Positions::counts`), `+580` (the `counts` line of `read` only).
- **S2:** tatic-wasm `source.rs` `+18`, `sim/tests.rs` `+5`; `gate.rs` `+60`, `+74`, `+86`, `+139` (`want` check),
  `+154`, `+177` (`nested`, `next_form`), `+218`; `reach.rs` `+231`..`+328` (module doc), `+342` (imports;
  `mod tests;` moves to the file's end), `+366`, `+383` (`Scan`, `UseCounts`, `Ctx`, `Binder`), `+495`, `+509`
  minus `phase_steps`, `+538` minus `PHASE_STEPS`, `phase_steps`, `probe_extra` (and `Reach::unary`, see B), `+580`
  minus `PHASE_STEPS`/`phase_steps`, `+623`..`+897` (`add` count, `lambda`, `call` order, `walk`, `scan*`,
  `unknown`, `solve(nest)`, `sites_agree`, `binder`, `resolve`, `leaf_chain`); `reach/tests.rs` `+979` (the six
  scan tests); `gate/tests/baseline.rs` `+1090`; `closure_containment.rs` `+1103`, `+1112` minus `Tally` and
  `TATIC_TRACE_LITS` (`inputs(.., 6)`), `+1182`..`+1258` minus the `Tally` lines and `hand_containment`;
  `gate/tests/gate.rs` `+1305`, `+1314` (both re-derived, B); `gate_reach.rs` `+1340` (only `CROSSED_TYPED`), `+1386`
  (re-derived, B); `jit/compile.rs` `+1797`, `+1809` (`nested`), `+1855`, `+1886`, `+1896`; `compile/tests.rs` `+1951`,
  `specialise/tests.rs` `+2044` (re-derived, B); `closure_trace.rs` `+2084`..`+2793`.
- **S3:** `jit/compile.rs` `+1921` (the switch to `expand_recs`); `specialise.rs` `+1990`..`+2029` are the switch
  only: S3 deletes the `I` instead of adding `with_id`.
- **Superseded:** `gate.rs` `+113`, `+127` and `compile.rs` `+1788` (S1) by s1's hunks, `shape.rs` `+1963` (S1) by q4
  `+212`, `gate_reach.rs` `+1327` (doc) by m3 `+275` and the test of `+1340` by m3 `+286` (S2).
- **Must not land:** `jit.rs` `+1766` (`sample_arg_vectors` made `pub`), `compile.rs` `+1911`, `+1930` (C),
  `jit/tests.rs` `+2057`, `+2066` (path asserts turned into prints: restored and re-derived, B), `gate_reach.rs` `+1395`
  (`g1_shapes`, `g1_probe`, `run_fragment`, `same`, `shown`, `oracle_line`, `k3_crossed_terms_through_the_gate`,
  `k4_budget_series`): Task 0's probe patch takes `g1_probe` and its helpers on trees without k4 (the spike tree has
  them: Task 5); `Answer`/`same` (and `run_fragment` if needed) are re-added beside the `CROSSED` test only as Task 9
  needs them.

m3 (`m3-kinds-in-the-reading.patch`): **S2:** `reach.rs` `+5`, `+14`, `+30` (docs), `+47` (`nums`), `+57` without
`kf`/`KINDS_OFF` (the check runs unless a test calls `closures_unkinded`, Task 8), `+90`, `+98`, `+115`, `+127` with
every `kf(..)` test removed (sinks, births and entry parameters always on; the head rule `h` is not built: spec,
Number marks, `decided against`), `+155` (`kinds_agree` without `nest` and without the `h` loop); `reach/tests.rs`
`+203` (the four kind tests) and `+190` rewritten to `closures_unkinded`; `gate_reach.rs` `+275`, `+286` (the
`CROSSED` test as m3 wrote it, over `checked_unkinded`; `CROSSED_TYPED` is k4 `+1340`; `EXTRA` is used only by a
`k3_*` test and does not land), `+350` (`checked_unkinded`: Task 9). **Must not land:** `+67`, `m3_shape_types` (a
print), `m3_fuzz_body`, the `k3_*` edits. `m3_gen` and `m3_self_applies` land with the seeded slice of `m3_fuzz_body`
(Task 9).

o5 (`o5-worklist-solver.patch`): **S2:** `reach.rs` `+5`, `+14`, `+24` (`VecDeque`), `+33` (`Clone` under test),
`+41` (the worklist `solve`); `reach/tests.rs` `+125` (`solve_passes`, `bound`, the random-graph test, minus
`same_fixpoint` and its `SOLVER_CHECKS` call), `+204` (the
edge-charge test, `two_waves`, `chain_term`, the chain test re-derived without `PHASE_STEPS`, B). **Must not
land:** `+95`, `+107` (C: the per-reading cross-check; the random-graph test keeps `solve_passes` as the specification),
all `gate_reach.rs` hunks.

q4 (`q4-free-indices-memo.patch`): **S1:** `shape.rs` `+212` (`peel_at` walking `count` binders) and the oracle
`peel_at_by_the_whole_chain` with its test `peel_at_takes_the_first_binders` from `+236`; the rest of q4 landed in
d8f0cb7f. **S2:** `reach.rs` `+77` (the lazy `chain` closure in the walk's `Shape::Combinator`
arm: an eager `peel` there makes `a_lambda_of_many_binders_is_peeled_once` quadratic and uncharged); `reach/tests.rs`
`+96` is covered by t1's tests in `gate/tests/reach_cost.rs`. **Must not land:** `gate_reach.rs` `+163`.

s1 (`docs/runs/2026-12-14/patches/s1-captures-from-the-reading.patch`): **S1:** `gate.rs` all hunks (`peel_at` kept in
`source_fn`; `nested` absent until S2), `reach.rs` `+148` (the added `Positions::caps` sentence, and `free_indices` in
the shared-code sentence, which HEAD lacks at line 61; `+130`, `+139` and `+218` are in HEAD already), `+161`
(`Positions::caps`), `+173`, `+197`; `capturing.rs` `+250`, `+259` (with
`build_unchecked(s, h, &positions)` until S2 adds `nested`); `compile.rs` all hunks; `lower_wat.rs`
`+510`..`+530`; `shape.rs` `+543`, `+562`, `+572` (both `cfg(test)` attributes); `independence.rs` `+609`.
**Must not land:** `reach.rs` `+183`, `+208` (counters), `reach/tests.rs` `+231`, `gate_reach.rs` all,
`shape.rs` `+552`, `+587`, `+596`.

### B. Tests pinning old declines, re-derived in S2 (12 lib tests failed on every spike tree, runs
`2026-12-13-m3-final-suite2`, `2026-12-13-o5-suite`, `2026-12-14-r-s1-caps-lib-final`)

`gate::tests::baseline::{baseline_fixture_matches, census_gate_work}`, `gate_shapes::{call_indirect_mutants_keep_
their_layers, every_shape_has_its_answer}` (the `SHAPES` answers), `jit::compile::tests::{a_mixed_arity_unary_module_
nests_a_four_argument_call, partial_application_of_a_literal_lambda_compiles}`, `jit::tests::{a_captured_value_
through_an_inconsistently_called_parameter_installs_curried, a_runtime_chosen_literals_own_instance_installs_curried,
a_specialised_term_that_needs_the_curry_installs, an_ill_typed_branch_off_the_samples_is_not_miscompiled,
an_ill_typed_mixed_arity_term_is_declined_after_the_curry, the_mixed_arity_closure_loop_installs_curried_through_the_
gate}`; integration `golden_wat::every_benchmark_term_lowers_to_its_golden_wat`, `compile_fuzz::a_branch_that_goes_
wrong_off_the_samples_is_never_installed`; the `CROSSED` test (`every_way_a_call_reaches_a_closure_of_another_width_
is_not_covered`, becomes m3's); `jit::tests::a_closure_of_the_wrong_arity_off_the_samples_is_not_installed` and
`compiled_from_the_curry`'s callers (k4 turned their path asserts into prints); possibly the step bounds of
`gate/tests/reach_cost.rs` (the scan and solver add steps: spec, Cost, "3d+14" moves; an inference, none of the 12).

### C. Must not land (every stage greps `crates/` before its last commit)

`TATIC_M3`, `TATIC_S1_NODIFF`, `TATIC_TRACE_LITS`, `TATIC_G1_HAND`, `TATIC_K4_*`, `TATIC_HAND`, `closures_with`,
`build_from`, `PHASE_STEPS`, `phase_steps`, `probe_extra`, `KINDS_OFF`, `kf(`, `SOLVER_CHECKS`, `same_fixpoint`,
`ORACLE_CHECKED`, `ORACLE_SKIPPED`, `FV_NODES`, `FI_NODES`, `DIRECT`, `CURRIED`, `Tally`, `with_id`, `curry_with`,
`#[ignore]` tests named `g1_*`, `k4_*`, `m3_*`, `hand_containment`. `PEEL_STEPS` is landed (d8f0cb7f) and
stays. The `TATIC_` grep over `crates/tatic/src` must show only the names present at d8f0cb7f:
`TATIC_REPLAY_{IN,OUT,BUDGET,PIPELINE}`, `TATIC_TRACE_{IN,FUEL}`.

### D. Mutants per trusted part (planted one at a time in a throwaway worktree, Task 12; each must fail a named test)

Each line: fault; the test it must fail (k4's, o5's, m3's or this plan's). M1-M6 are k4's six mutants (runs
`2026-12-13-k4-mut1` to `-mut6`, not recorded as diffs; each fails the Task 8 test of its part).

- M1 `UseCounts::meet` keeps the larger of two counts.
- M2 `scan_args`'s saturated arm flows nothing.
- M3 `scan_args`'s over-applied arm flows `Count(1)`.
- M4 `scan` skips `unknown` for a lambda used as a value.
- M5 the walk's `SelfCall` arm passes `None` as scan.
- M6 `UseCounts::solve` charges nothing per pop.
- M7 the `If` context: arms walked with `None`; its Task 8 test.
- M8 `resolve` never reports a `Rec` value unread; its Task 8 test.
- M9 the entry `Rec` added with `Some(1)`; its Task 8 test.
- M10 `sites_agree` returns `Some(())`; the `CROSSED` test's four ill-typed `NotCovered` answers.
- M11-M13 no sink for the entry's result (`read`), for conditions (`walk`'s `If` arm), for operands (`walk`'s `Prim`
  arm) (m3's `R`, `C`, `O`); `a_closure_never_reaches_an_operand_a_condition_or_the_entrys_result`.
- M14 `read` without entry parameters as births; `a_class_that_holds_a_number_and_a_closure_is_refused`.
- M15 `gate.rs#apply` draws the form after reading the arguments; `forms_follow_the_walks_pre_order`.
- M16 `kinds_agree` returns `Some(())`; the Task 9 seeded slice (else its count or seed is raised until it fails).
- M17 `width_check` takes `counts[p] + 1`; its Task 9 test of a flat and a nested call of two arguments.
- M18 `#[cfg(test)] mod tests;` moved above `fn closures`; `the_width_check_shares_no_code_with_the_builder` (Task 6's
  region assertion). (`peel_at` and `classify` faults are red-first in Tasks 3 and 11.)

## Tasks (numbered 0, 3, 5, 6, 8-15; the gaps keep the cross-references stable)

### Task 0: Baselines on the d8f0cb7f code (a throwaway probe patch; nothing lands)

**Files:** none tracked but this plan's front matter (`status: active`), `docs/runs.md` rows and
`docs/runs/<today>/patches/grouping-probe.patch` (the record).

**Interfaces:** HEAD's code is d8f0cb7f's (`git diff --stat d8f0cb7f HEAD -- crates scripts` is empty), so every
baseline is taken now, in `W-probe` with the patch: B0 (plain replay), B0p (pipeline replay), B0g (probe), B0f
(`compile_fuzz` tables). The patch is for trees without k4 (HEAD, S1; later trees re-port it by hand: S2 needs only the
`wat` and `tables` ports, S3 re-ports `DIRECT`/`CURRIED`). It gives each replay row the last cells `curried=<0|1>`
(`CURRIED`), `nest=<0|1>` (`Reach::nest`) and `tables=<n>` (`frag.tables.len()`), re-deriving `replay.rs`'s cell-count
and last-cell assertions, and writes each row's `frag.wat()` text to `%RUN_DIR%\wat\<row>.wat` (compared by `diff -r`);
a `gate/tests/probe.rs` with k4's `g1_probe` (`+1426`), `run_fragment`, `same`, `shown`, `DIRECT`, `CURRIED` and `pub`
`sample_arg_vectors`, plus rows for `samples::corpus()` and the terms of `golden_wat.rs`'s `rejects()` (private to
that integration crate: copied into the patch), its `extra` column `-`
(Task 5 adds the per-module flat/nested-call columns on the spike tree only); and an `eprintln!` of
`frag.tables.len()` per compiled term in `compile_fuzz`.

- [ ] **Step 1: The patch.** In `W-probe`, write it; run its replay test; Expected: PASS. Save `git diff` as the
  patch above.
- [ ] **Step 2: Runs** (each `-Kind probe`; the first build is cold): `grouping-b0-plain` and `grouping-b0-pipe`
  (`census_replay`, `#[ignore]`: `-- --ignored`, on `docs/runs/2026-12-11/census-fr.tsv`,
  `TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv`, pipeline with `TATIC_REPLAY_PIPELINE=1`), `grouping-b0-probe`,
  `grouping-b0-fuzz` (`compile_fuzz`), and on the main tree `grouping-b0-lib` (lib suite, `tatic-wasm`, `golden_wat`,
  `compile_fuzz`). Expected: 1806 rows each; the probe's row count is whatever B0g gives (the recorded 1869 used a hand
  file kept in a session scratchpad, not in the repo); the probe's installed disagreements with `eval` recorded (B0g);
  lib all passed (counts recorded). The goldens and `gate_work_census.txt` are tracked: git is their baseline. Record
  each run's wall time (Global Constraints, Durations).
- [ ] **Step 3: Commit** this plan (`status: active`), the patch and the `docs/runs.md` rows.

### Task 3: `peel_at`, counts and captures by position; the four `free_vars` callers read the reading (S1)

**Files:** Modify `crates/tatic/src/gate/reach.rs`, `crates/tatic/src/gate.rs`, `crates/tatic/src/jit/compile.rs`,
`crates/tatic/src/jit/shape.rs`, `crates/tatic/src/jit/lower_wat.rs` (comments),
`crates/tatic/src/testing/independence.rs` (comment), `crates/tatic/src/gate/tests/capturing.rs`, `PARKED.md`,
`docs/TOUR.md`, `docs/proven.md`, `docs/runs.md` (rows).
**Interfaces:** The signatures are s1's (A). At S1 `counts[p]` is `peel`'s whole chain (spec, Where the count lives)
and `caps[p]` is `Slots::add`'s list, moved out (`std::mem::take`) in `read` after the walk and already asserted equal
to `free_vars` by `Slots::add` in test builds; `Slots::add(h)` keeps its signature. `parse`'s `CombinatorCall` arm
discards the count `captures` returns (`let (_, caps) = captures(rd, pos)?`; S2 adds the check).

- [ ] **Step 0:** `peel_at` and q4's oracle and test (A, S1), tests first: `-- peel_at` FAILS to compile; add
  `pub(crate) fn peel_at(store, h, count) -> Option<(usize, Hash, bool)>` in `shape.rs`; PASS.
- [ ] **Step 1:** Port s1's test (A, `capturing.rs` `+259`) after adding the two `Positions` fields in `read`. Run;
  Expected: compiles, FAILS at its `Rejected(Layer::Walk)` assertion (the builder ignores the reversed copy).
- [ ] **Step 2:** Port s1's `gate.rs` and `compile.rs` hunks without `nested` (A). Run `-- capturing gate_reach`;
  Expected: PASS. `positions(..)` and `read_cost(..)` still compile.
- [ ] **Step 3:** The `cfg(test)` on `free_vars` and `collect_free_vars`, docs and comments (A, s1 `+543`..`+572`).
  Expected: `cargo build -p tatic` (no test) has no `free_vars` caller left; that is the guard (spec, Checks:
  compiler-guarded, no script).
- [ ] **Step 4: Runs** as Task 0 Step 2, names `grouping-s1-*`, the replays and probe in `W-probe` moved to S1 with
  the patch. Expected: replay files byte-identical to B0/B0p (`cmp`), probe rows identical but the `extra` column, lib
  B0's count + 2 new passed (`peel_at_takes_the_first_binders`, the reversed-layout test), goldens and
  `gate_work_census.txt` unchanged (`git status` clean after the run), `diff -r` of the wat directories empty. Count
  the assert of `Slots::add` (a `W-probe`-only counter) and record it as the S1 baseline (the spec's 50,546 checked,
  18 skipped were taken on the s1 spike tree, which reads differently: for comparison only). An assert failure or any
  difference from B0: **STOP**.
- [ ] **Step 5: Docs.** Delete PARKED "Quadratic uncharged `free_vars` walks in the gate and the compiler"; in PARKED
  "Closures of more than one arity in one module" replace the `free_vars` clause ("shared by the gate, the builder and
  the test oracle") by `free_indices` alone and `free_vars` as the test oracle; TOUR line 26 (`free_vars` is a test
  oracle, captures by position); `docs/proven.md` lines 99, 137 (captures come from the reading, `free_indices` order).
  Grep `docs/ PARKED.md crates/` for `free_vars` and fix every stale production claim. Add the entries of spec,
  Parked on landing that S1 leaves (its captures' three), each with its trigger. One commit for Steps 0 to 5,
  "Grouping S1: counts and captures by position".

### Task 5: Entry gates before S2 (spike tree; **STOP** on failure)

**Files:** none tracked but `docs/runs.md` rows and the spec's Checks (the numbers).

- [ ] **Step 1:** `W-spike` at 91c20bbf; `git apply` k4, m3, o5, q4, s1 (`git apply --check` passed on that tree: "The
  fold step (2026-12-11)", s1 block); k4 brings `g1_probe`, so the Task 0 patch is not applied: add only its replay
  cells and the `compile_fuzz` `eprintln!` of `frag.tables.len()` by hand, and the per-module flat and nested call
  counts (arguments from `Reach::sites`; k4's `probe_extra` `fm` has none) to the probe's print. Probe run
  `grouping-gate-spike` over the census, `SHAPES`, `rec_expansions`, the hand rows and `golden_wat`'s terms (add
  those rows as in Task 0); `compile_fuzz` (`grouping-gate-fuzz`); both print the columns of B0g and B0f.
- [ ] **Step 2: Tables per module.** The maximum over census, corpus and `compile_fuzz`, and every module over
  `MAX_TABLES` (100), against B0g, B0 and B0f (same columns). Pass: no module newly over 100; else **STOP** (spec,
  Checks). Write the maximum and the run ids (B0 baselines too) into the spec's Checks.
- [ ] **Step 3: Mixed modules.** Count the census modules with a flat and a nested call of two or more arguments side
  by side (spec, Checks, "Census modules with a flat and a nested call"). Either count: **STOP** and report; S2 starts
  on the user's choice.

### Task 6: Split `gate_reach.rs` at `SHAPES` (S2, first commit)

**Files:** Modify `crates/tatic/src/gate/tests/gate_reach.rs`, `crates/tatic/src/gate/tests.rs`,
`crates/tatic/src/gate/tests/closure_containment.rs`, `crates/tatic/src/jit/tests.rs` (cites), `PARKED.md` (cite);
create `gate/tests/gate_shapes.rs`.

- [ ] **Step 1:** Move `Expect` (line 215), `SHAPES` (doc block from about line 221), `every_shape_has_its_answer` and
  everything after it to the new file (`pub(crate) mod gate_shapes;`); `gate_reach.rs` imports `Expect` back if it
  still uses it, and `TWO_WIDTHS` (line 19) becomes `pub(super)` for the moved tests; `closure_containment.rs`
  imports `super::gate_shapes::SHAPES`; the independence test moves with them and
  reads `include_str!("../reach.rs")`. Fix the cites of moved items (`jit/tests.rs`, `PARKED.md`, other
  `gate_reach.rs#`): run `scripts/check/cite_check.sh` and fix what it names. Run `-- gate_reach` first and record
  the count; after the move `-- gate_reach gate_shapes`; Expected: the same total.
- [ ] **Step 2: The independence test sees `closures`.** In the moved
  `the_width_check_shares_no_code_with_the_builder` (`gate_shapes.rs`) assert that `fn closures` occurs in `reach.rs`
  before its `#[cfg(test)]` / `mod tests` pair (spec, Landing S2; `testing/independence.rs` is unchanged). Expected:
  PASS (no `mod tests` in `reach.rs` yet; M18 in Task 12 shows it fails once `mod tests;` is misplaced). Commit both
  steps.

### Task 8: The reading (S2)

**Files:** Modify `crates/tatic/src/gate/reach.rs`, `crates/tatic/src/gate.rs`, `crates/tatic/src/jit/compile.rs`,
`crates/tatic-wasm/src/machine/source.rs`, `crates/tatic-wasm/src/machine/sim/tests.rs`,
`crates/tatic/src/testing/closure_trace.rs`, `crates/tatic/src/gate/tests/closure_containment.rs`,
`crates/tatic/src/gate/tests/baseline.rs`, `crates/tatic/src/gate/tests/gate.rs`,
`crates/tatic/src/gate/tests/reach_cost.rs`, `crates/tatic/src/gate/tests/capturing.rs`,
`crates/tatic/src/gate/tests/gate_shapes.rs`, `crates/tatic/src/jit/compile/tests.rs` and
`crates/tatic/src/jit/specialise/tests.rs` (`Reach::nest` readers); create `gate/reach/tests.rs`.
**Interfaces:** signatures as in A's S2 hunks, except:
- `closures(store, entry)` is the shared reading plus the kinds check; `#[cfg(test)] pub(crate) fn
  closures_unkinded(store, entry)` is the reading alone (Assumptions; no parameter in production).
- Spec, Landing, for the open-entry line and `Slots::add`; plan-side: `parse`'s `CombinatorCall` checks
  `callee == want` (k4's `want`) until Task 11.

- [ ] **Step 1: Tests first** in `gate/reach/tests.rs` (`mod tests;` is the last item of `reach.rs`): k4's six scan
  tests (`+979`, `wide` over `closures_unkinded`; not its pass-charge test, which o5's edge-visit test
  replaces), o5's solver tests (`+125`), m3's four kind tests (`+203`), and the
  new: `an_ifs_arms_take_the_count_of_its_context` (an `If` of two two-binder lambdas as a let's argument called with
  two arguments: `counts` holds two 2s; arms walked with `None` give two 1s), `a_rec_value_called_short_of_its_chain_
  is_not_read` (a two-binder `Rec` let-bound and called with one argument: `closures_unkinded` is `None`),
  `a_rec_entry_is_read_with_its_whole_chain` (`(rec f (n m) ..)` as entry: `counts.last() == Some(&2)`). o5's chain
  test is among its ported tests. Expected: FAIL to compile.
- [ ] **Step 2: Port** the S2 hunks of k4, m3, o5 and q4 `+77` (A) onto `reach.rs`, `gate.rs`, `compile.rs`,
  tatic-wasm and the oracle. Of k4's `Checked` and `Tracer` counters only `violations` and `width_violations` land.
  The `Reach::nest` readers in tests change only to compile (`.nested` or the per-site form); B's pins are Task 10's.
  Run `-- gate::reach::tests the_width_check a_lambda_of_many_binders_is_peeled_once reach_cost`; Expected: the lib
  test crate compiles; the reach tests, the width check and that t1 test PASS; a `reach_cost` step bound may FAIL (B:
  re-derive in Task 10). `cargo test -p tatic-wasm -- sim apply`; Expected: PASS (the whole crate: Task 10 Step 1).
- [ ] **Step 3: Size.** `reach.rs` is near 1000 lines (spec, End-state fit): when `size_check.sh` fails, the
  scan and solver move to `reach/scan.rs` (a pure move of working code, with a TOUR line) in their own commit, which
  already holds the marks and their consumers (no tip without them), and the independence test's region covers both
  files in that commit. Commit (the old pins of B still failing: no tip until Task 13).

### Task 9: Gate-level tests (S2)

**Files:** Modify `gate/tests/gate_reach.rs`, `gate/tests/gate_shapes.rs`.

- [ ] **Step 1:** The `CROSSED` test and `CROSSED_TYPED` (A) with m3 `+350`'s `checked_unkinded`, ported to pass
  `&reach.nested` (k4's `unchecked` passes `&[]`: not its model). Expected: the two well-typed cases `Accepted`, the
  four ill-typed `NotCovered` from the gate alone, the engine installs exactly the typed ones and agrees with `eval`.
- [ ] **Step 2:** New, in `gate_shapes.rs`: `a_module_with_a_flat_and_a_nested_call_of_two_arguments_is_accepted`;
  `a_builder_that_groups_otherwise_than_the_reading_is_rejected` (`build_unchecked` with every `nested` flag flipped,
  and with one `Positions` count changed: each `Rejected`); `forms_follow_the_walks_pre_order` (a call inside an
  argument of a call of the other form, and `((lam (e) ..) (f x y) z w)`: `Accepted`, and `nested` lists equal what
  the builder drew);
  `a_seeded_slice_of_untyped_terms_never_installs_a_wrong_fragment` (m3's `m3_gen` and `m3_self_applies`, seed 1,
  200 terms, compiled over `closures_unkinded`, run on m3's grid: no `Accepted` fragment disagrees with `eval`;
  about seconds, measured before committing, else fewer terms; M16 in Task 12 shows it holds a wrong fragment the
  marks stop, and records how many).
- [ ] **Step 3:** Run `-- gate_reach gate_shapes`; Expected: PASS but B's `every_shape_has_its_answer` and
  `call_indirect_mutants_keep_their_layers` (Task 10). Both files stay under 1000 lines. Commit. Their red step is
  Task 12's M15 (they follow the code they pin).

### Task 10: Old pins re-derived (S2)

**Files:** the tests of list B, `crates/tatic/tests/golden/*.wat`, `gate_work_census.txt`.

- [ ] **Step 1:** Lib suite, `tatic-wasm`, `golden_wat` and `compile_fuzz` through `run.ps1` (`grouping-s2-lib1`).
  Expected failures, by assertion only: a subset of list B (its integration tests included). Any other: **STOP**.
- [ ] **Step 2:** Re-derive each by what it pins (B): a form claim asserts `Reach::nested`, a count claim
  `Positions::counts`, not the new number; no `Reach::unary` lands. `SHAPES` rows from the reading, each moved row
  checked by `every_closure_call_the_interpreter_makes_on_a_fixture_is_in_its_sites_class` (the census oracle runs in
  Task 13); goldens and work goldens regenerated once and their diff read once (spec, Landing: after
  the marks). Commit with the moved names and the golden diff summary in the message.
- [ ] **Step 3: u1's baseline.** In `W-probe` at this commit (the `wat` and `tables` cells ported, Task 0 patch), both
  replays and the probe (`grouping-s2-pre-u1-*`). Task 11 diffs against them.

### Task 11: u1, the call-head dispatch in `classify` (S2, own commit)

**Files:** Modify `crates/tatic/src/jit/shape.rs`, `crates/tatic/src/gate/reach.rs`, `crates/tatic/src/gate.rs`.
**Interfaces:** Spec, Decisions u1; plan-side: the scan's `App` arm keeps its `Binder` lookup for a variable head.

- [ ] **Step 1:** Test `classify_takes_the_head_count_and_refuses_an_under_applied_rec` in `shape.rs`: a lambda of 3
  binders under 2, 3, 4 arguments gives arity 2, 3, 3; a `Rec` of 2 under 1 argument is `OtherCall`, under 2 and 3
  arity 2. Expected: FAIL.
- [ ] **Step 2:** Implement; delete the walk's `min`, `parse`'s local `want` (its check becomes `callee == arity`
  from `classify`) and the scan's second dispatch. Run the
  targeted reach, gate, shape tests; Expected: PASS.
- [ ] **Step 3: Three-reference rerun.** `W-probe` (moved to HEAD, Step 2's uncommitted diff copied in) with
  `q3-shape-audit.patch` ported by hand, its `ref_shape` given u1's rule; run
  `q3_differential_on_the_corpus_and_the_census`, `q3_differential_on_random_terms`, `q3_hand_terms`,
  `q3_self_call_matching_hand_cases` (`grouping-u1-q3`). Expected: every subterm agrees.
- [ ] **Step 4: WAT.** Lib suite and `tatic-wasm` after the edit, then replays and
  probe (`grouping-u1-*`) against Task 10 Step 3's. Expected differences: none (`compile.rs`
  ignores `arity` and declines an under-applied head either way; the scan reads the same counts), an inference; list
  any moved row and **STOP** for the user's choice (spec: u1 comes with its listed wat
  differences). Commit "shape: u1, the head count in classify".

### Task 12: Mutants (S2, throwaway)

- [ ] **Step 1:** Plant D's mutants one at a time in `W-probe` at Task 11's commit (q3's diff discarded), by Edit
  in a sweep script. One `-Kind sweep` run `grouping-mutants` runs `cargo test -p tatic --lib -- gate` per mutant,
  `git checkout`s, and writes the fault-to-failing-test table to `%RUN_DIR%\checkpoint\headline.txt` (no patch files
  kept). Expected: each fails its named test. A survivor: add the test that kills it to Task 9's or Task 8's file, or
  **STOP** if no test can.

### Task 13: S2 verification, the parked entries and docs (S2, last commit)

**Files:** `PARKED.md`, `docs/TOUR.md`, `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`,
`crates/tatic/src/jit/compile.rs` (`Decline::Outside` doc), `crates/tatic/src/jit/lower_wat.rs` (width comment,
lines 132-138), the spec (Checks numbers; the stale "built yet", "not built" and "until S2" sentences), `docs/runs.md`,
the test files Task 12 may add to (`gate/reach/tests.rs`, `gate_reach.rs`, `gate_shapes.rs`).

- [ ] **Step 1: Runs** `grouping-s2-*`: `compile_fuzz` (its `tables` print ported to the S2 `W-probe` tree) and the
  oracle (`census_containment`, `#[ignore]`: `-- --ignored`, `TATIC_TRACE_IN` on the census; 0 tests run is a
  failure), `golden_wat`, and the lib suite if Task 12
  added a test (the replays are Task 11 Step 4's). Expected: the probe's disagreements with `eval` 0 over census
  and corpus (pipeline; B0g its baseline; the direct route only by the hand `g1:d:` rows, Assumptions); oracle: 0
  violations, 0 width violations; the `tables` maximum per module over census, corpus and `compile_fuzz` against
  B0, B0f and Task 5, no module newly over `MAX_TABLES`. Else **STOP**.
- [ ] **Step 1b: WAT classes.** List every B0 census and probe row with `curried=0 nest=0` whose saved wat text
  differs from B0's (`diff -r`) and class it by reading: the kind marks refuse a typed term; a `Rec` value the walk
  declines (the spec's `Rec` exception is exactly census term `d2ddfdb1d7`); a lambda-less call (none expected). An
  unclassed row, or a second `Rec` row: **STOP**.
- [ ] **Step 2: PARKED.** Add the entries of spec, Parked on landing that S2 leaves (S1's three went in at Task 3),
  each with its trigger, and its `decided against`. Rewrite "Closures of more than one arity in one module",
  "The minimal curry rewrite set", "The curry's identity is a call the gate proves" (and plan ID1: "mode of the
  module" becomes the extended scan with number marks) and "Stage-2 task-3 review minors" (m4 only: `source_fn`'s
  `nest` becomes `nested`, still 9 arguments; (m3) stays: `Slots::solve` still calls `members()` per pass). Tasks 8 to
  13 are one unit; a stopgap's entry lands with it.
- [ ] **Step 3: Tour and comments.** Line 35 (`Reach::nest` to per-site forms, counts and captures by position), line
  81 (the reading's declines). Reword `compile.rs#Decline::Outside`'s doc and `lower_wat.rs`'s comment (lines 132-138,
  "unless it is unary (`Reach::nest`)") for per-site forms and per-hop widths. `tour_check.sh` passes. Grep
  `Reach::nest`, `nest_calls`, `widths_agree`, "unary module", "non-unary", "is unary", `Reach::unary` over
  `crates/tatic docs/ PARKED.md`. Commit "Grouping S2: the reading groups binders". S2 is landed here.

### Task 14: Entry gates before S3 (throwaway; **STOP** on failure)

- [ ] **Step 1: `BadTrace`** (first: it changes the curry the arms measure). In the main tree (S2's), tests first in
  `jit/compile/tests.rs` (`BadTrace` is raised in `compile.rs` after `curry`, lines 515 and 532, so `curry`'s own tests
  cannot see it), through `compile_specialised` (pipeline): PARKED's minimal term
  `(lam (x) (rec f1 (v2 v3) (rec f4 (v5 v6) 0)))` and one term each for the finding's three shapes (a `Rec` whose body
  is a multi-binder `Rec`, a multi-binder `Rec` in a `let`, in an operand). A `BadTrace` FAILS its test; fix it or
  decline the term without `builder_bug` in `specialise.rs#curry` or `compile.rs`, PASS, commit "curry: no BadTrace on
  a multi-binder Rec". No fix found: **STOP**, S3 held. Record counts in the spec.
- [ ] **Step 2: Three arms.** `W-arms` at Step 1's commit with k4's `specialise.rs` hunks (`+1990..+2029`) as the
  one switch between three arms (the `I` curry as is; expansion alone; no curry: `compile_candidate` keeping only its
  specialised-term and base attempts), the Task 0 `wat` and `tables` cells ported, and `m1_fuzz.rs` from
  `m1-typed-fuzz.patch` ported by hand (its `closure_trace.rs` hunks conflict with S2). Over the typed generators
  (`fuzz_gen`, m1's templates), the corpus and the census (pipeline replay and probe, with their `wat/` and tables,
  per arm, `grouping-arms-<arm>`, each a `-Kind sweep` run through `run.ps1`): terms compiled in one arm and declined
  in another, `Rec` values and classes holding two counts among them; a `Decline::Bug` is counted apart from a loss.
  Pass and the no-expansion case: spec, Checks, "Before S3".
- [ ] **Step 3: Record.** One PARKED entry per listed loss (what, why parked, trigger, evidence, status), committed with
  the spec's counts; **STOP** for the user's go on S3 (a no removes the three throwaway worktrees: Global Constraints).

### Task 15: Expansion alone (S3), verification and docs

**Files:** Modify `jit/specialise.rs`, `jit/compile.rs`, `jit/specialise/tests.rs`, `jit/compile/tests.rs`
(`compile_curried` at 634-636), `jit/tests.rs`, `gate/tests/baseline.rs` (`curry` callers, lines 421, 455), all under
`crates/tatic/src/`; `docs/TOUR.md` (lines 27, 80: the cites of `curry`, `compile_curried`), goldens.
**Interfaces:** spec, "What is left of the curry" and End-state fit: `curry` is renamed `expand_recs` and
`compile_curried` `compile_expanded` (S2's tests "through `curry`" and the cites follow); deleted: `id`, `inserted`,
`strip`, the `BetaV` half of the trace and the base-holds-`I` decline.

- [ ] **Step 1:** Delete and rename as above (the trace-replay tests cover `Kind::Eta`). Run `-- specialise compile
  baseline`; Expected: the tests asserting an inserted `I` FAIL (re-derived to the expansion), the rest PASS; lib
  suite: only goldens of terms that compiled through an `I` move (diff read once). No commit until Step 3.
- [ ] **Step 2: Runs** `grouping-s3-*`: lib, `tatic-wasm`, `golden_wat`, then Task 13 Step 1's `compile_fuzz` and
  oracle, and the plain and pipeline replays and probe in `W-probe` moved to this tree (S3 re-ports `DIRECT`/`CURRIED`
  and the `tables` print). Expected: answers identical to the interpreter, 0 violations; the plain replay and its wat
  as Task 13's (byte-identical: it never reaches the curry); the pipeline replay, probe and corpus tables and wat as
  Task 14's "expansion alone" arm (`diff -r` against its saved `wat/`). Else **STOP**.
- [ ] **Step 3: Docs.** The docs of spec, Landing S3 (TOUR prose, glossary and data flow step 5; `docs/proven.md`; the
  2026-11-17 spec marked superseded; the comment sweep `grep -rn 'curry\|the I\b' crates/tatic/src`); PARKED "The
  curry's identity is a call the gate proves" and "The minimal curry rewrite set" (its `I`-closure premise is gone)
  deleted, "Curry declines a base its replay cannot reach" and "The curry's `BadTrace` ..." updated; the other PARKED
  entries ID1's row (gate-build-cleanup plan, End-state fit) says S3 closes or halves, found by grepping `curry` and
  `I` in `PARKED.md`; plan ID1's line; the spec (also its stale "not built" sentences) and this plan `status: done`.
  One commit for Steps 1 to 3, "Grouping S3: the curry is the Rec expansion alone", then remove the three
  worktrees and their target dirs (Global Constraints).

## Assumptions and unverified

- The hunk map (A) is read from hunk headers and bodies, not applied; reach.rs line numbers after the rebase are not
  known, and whether k4 `+1809` and s1's `compile.rs` hunks apply with `nested` split out is unverified (Task 3 ports
  them by hand).
- The Task 0 patch is unbuilt: it is expected to apply at HEAD and S1 only.
- "Corpus" means `SHAPES`, `rec_expansions`, the probe's hand rows and `golden_wat`'s terms; "typed generators" means
  `testing/fuzz_gen.rs` and m1's templates. The spec does not define either.
- `closures_unkinded` and `compile_expanded` are this plan's names (the spec says "a `cfg(test)` parameter of
  `closures`", here a `cfg(test)` function instead, and "renamed"). Only the hand `g1:d:` rows compare the direct
  route (`try_compile`) with `eval`; no census run does. The spec is edited only for Checks numbers and its stale
  "built yet", "not built" and "until S2" sentences (Tasks 5, 13, 14, 15); its 50,546 / 18 counts stay (Task 3
  retakes them).
