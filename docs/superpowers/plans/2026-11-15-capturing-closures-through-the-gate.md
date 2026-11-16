---
status: done
---

# Capturing closures through the gate Implementation Plan

**Goal:** `oversized_source_with_a_shrinking_step`, `over_application_if_between_closures` and
`over_application_if_between_closures_of_params` go from `NotCovered` to `Accepted` (34 / 6 / 0), with the closure
environment modelled on both sides: a direct record's env words are its leading parameters, and an allocated record
is allocated, stored and loaded through modelled rows over an abstract memory `Mem al nx ld st` that the source
threads exactly as the machine does.

**Architecture:** As spec Goals and D1-D7.

**Spec:** `docs/superpowers/specs/2026-11-15-capturing-closures-through-the-gate-design.md`, approved with O1 (row
handles), O2 (rename to `width`, step 1's first commit) and O3 (pads only on records whose code holds a `Br`). "D*n*",
"Checks", "Trusted base" and "Left to the builder" below are that spec's sections; read the cited section before each
task. What this plan decides beyond the spec is in each task's Interfaces and Traps.

## Global Constraints

- `MAX_GATE_WORK` = 2^21 = 2,097,152 (build + check, `tatic_kernel::work()`); it never changes in this plan.
- `proof/tests/baseline.rs#VERDICTS`: 31 `Accepted` / 9 `NotCovered` / 0 `Rejected` until a task moves a row; 32 / 8
  after Task 7; 34 / 6 / 0 from Task 11 on; 33 / 7 only if the user so decides at Task 7's stop.
- Goldens: the 34 `.wat` files under `crates/tatic/tests/golden/` (29 non-`REJECTED`, 5 `rejects_*`),
  `gate_work_census.txt` and `gate_work_shape.txt`. A golden step runs without `UPDATE_GOLDEN`, reports the per-file
  and compares the changed file names and `moved` lines with spec Checks, "Goldens that move", for this commit; then records with `UPDATE_GOLDEN=1` (it writes in place) and reads `git diff` of the goldens. On a move outside that set, or a listed target that does not move: `git checkout -- crates/tatic/tests/golden` and STOP. Re-run green. `run.ps1` runs `-Command` under `cmd`: write
  `-Command "set UPDATE_GOLDEN=1&& cargo test -j 10 ..."`.
- Printed forms, binders, row meanings and capture layout: spec D3, D4, D7.
- From Task 11 on, the only `raw(` calls in `crates/tatic/src/jit/lower_wat.rs` are inside `emit_wrapping_div`;
  `templates.rs` stays text.
- Guard loop before every commit, written as a loop (a brace-expanded `bash a b c` runs only the first script, and a
  bare `|| break` exits 0): `for c in cite tour size test_placement layout front_matter stack_literal catch_unwind; do bash scripts/check/${c}_check.sh || { echo "GUARD FAILED: $c"; exit 1; }; done`;
  add `doc_index_check.sh` when the findings index changes, `script_header_check.sh` when dated scripts change and `raw_check.sh` from Task 11 on.
- Size: a purely mechanical in-file
  split (a tests block to `foo/tests.rs`) is done inline as its own commit; a split that moves a module boundary is a
  Decide item for the user first (the spec authorises none). `proof/tests/gate.rs` is 935 lines: new gate tests go in
  the new `crates/tatic/src/proof/tests/capturing.rs`.
- **Commit procedure:** guard loop; `git diff --stat`; `git add` the task's Files and `docs/runs.md` by explicit path,
  plus every file the task's docs grep changed (named in the message); `git commit`. Never `git add -A`.
  `docs/runs.md` (and curated `docs/runs/2026-11-15/` rows) is staged from Task 1 on: each `run.ps1` call appends a
  row, and the rows are the evidence for each stop.
- **Trust record:** a change that falsifies a claim in `docs/proven.md`'s trust list (the "machine as a model",
  "registry pairing" and "function scaffolding" bullets) edits it in the same commit, after grepping the old wording;
  spec Trusted base is the content. Tasks 4, 5, 7, 9, 10 and 11 carry it.
- **Runs:** every `-p tatic` test run, quick filters included, goes through
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name v012-<task>-<what> -Affinity CFF -Command "cargo test -j 10 ..."`
  from bash (`-Kind probe` for counts and for every `sweep.sh run <label>`, `-Command "bash docs/runs/2026-11-15/scripts/sweep.sh run <label>"`; it exits 2 without `RUN_DIR`). Steps give only `<what>`; every call carries `-Affinity CFF`. Fixture offsets are read from a printed record, never guessed.
  `-p tatic-wasm` runs go direct; if the first takes over a minute, the rest are wrapped too.
- **cargo filters:** ONE positional filter per command; further filters go after `--`. A step listing several
  filters means one command and one `run.ps1 -Name` each.
  - `golden_wat` is `cargo test -j 10 -p tatic --test golden_wat` (a `--lib` filter never reaches it and passes
    vacuously).
  - `proof::tests::gate::` runs `gate_work_by_shape` but not the sibling `gate_mutants`; a bare `proof::tests::gate`
    runs all of `gate_mutants`. The quick gate pass is `proof::tests::gate:: -- --skip gate_work_by_shape`.
  - `print_baseline_rows` is `#[test] #[ignore]`: `-- --ignored --nocapture`, wrapped.
- **Cap check:** the gate-work tests print with `println!`, so run them with `-- --nocapture` and read the printed
  lines (the golden diff fails only at the test's end). `census_gate_work` prints `census_work <name> ..` for
  `Accepted` `VERDICTS` rows only (it has `doubling_d4`, not `doubling_12`); `doubling_12` is printed only by
  `proof::tests::gate::gate_work_by_shape` (`gate_work doubling_{8,10,11,12} ..`). Every cap check runs both, one
  command each. STOP if `doubling_12` or any `Accepted` row is at or over 2,097,152; report `doubling_12`'s margin
  against `gate_work_shape.txt` (0.755 of the cap at base).
- A target row is measured only after its `VERDICTS` entry is flipped to `Accepted`: `census_gate_work` skips the
  rest, so the stop could not fire.
- **Sweep:** `bash docs/runs/2026-11-15/scripts/sweep.sh` (Task 0) runs after Task 0 (`base`, `base-aa`) and after
  the u1, builder, binders, both t1 commits and each step; each task's sweep step names the label it diffs against.
  - The rule is spec Checks, sweep bullet: STOP on `Accepted -> other`, a new `Rejected`, a lost install, or a
    `BASELINE` move outside the targets and the step's named moves; a `NotCovered -> Accepted` move outside `VERDICTS`
    is listed, never a STOP. At u1, builder, binders and both t1 commits any move is a STOP.
  - `diff` prints a `msg` move apart from the STOP classes (spec Goals: each step lists the messages that moved).
  - A key (thread name or `Hash`) present on one side only is a test rename or addition: reported, never a STOP.
- "See it fail": a compile error naming the missing type, arm or method is red. Pure refactors (Tasks 3, 6, 8) have
  no red step; Task 2's mutants pass on first run and are checked by their asserted message.
- Golden, census, `gate_work_*` and `BASELINE` tests may be red until a task's golden step, `verdicts_match` not after its flip; any other failure is real.
- **Verdict stop** (every task whose gate step runs `verdicts_match`, the census or the sweep; spec Left to the builder): after the step's flips (Tasks 7 and 11 only), STOP if a target row is not `Accepted` or any other `VERDICTS` row changes kind (an `Accepted` row leaving `Accepted` included); report verdict, message and build + check; never edit the term, row or assert to fit.
- A test marked "not a census row" or "if parse refuses": if the expected verdict is not met, pin the measured verdict and message and report it as a finding; never weaken the assert.
- No python; never let it read stdin (`python -P f.py < /dev/null` only if unavoidable).
- **STOP** means: halt; `git add` the task's new untracked files by path, then
  `git stash push -- crates docs scripts PARKED.md CLAUDE.md ROADMAP.md ':!docs/runs.md' ':!docs/runs' ':!docs/superpowers'`
  (the run rows, spec and plan stay out); never `git checkout -- .` or `git stash -u`; report which stop fired, the
  number (build + check, or verdict and message) and the spec's options; wait. A step that says "revert the named
  commit" does that instead. No row is shrunk to fit and no stop is taken silently.

## Review Focus

1. A `Pointer` record of width 0: `Rejected(Pairing)`, no underflow (`a_width_zero_pointer_record_fails_the_width_check`, Task 7).
2. A capture list with a gap: read by `free_vars` rank (`a_capture_gap_reads_by_free_vars_rank`, Task 7).
3. A capturing direct loop: `Accepted` (`a_capturing_direct_loop_is_accepted`, Task 7).
4. Two live head slots: the inner call gets another slot (`nested_head_slots_do_not_collide`, Task 10).
5. A capturing `Pointer` loop: `Accepted`, or the refusal named (`a_capturing_pointer_loop_is_accepted`, Task 11).

---

### Task 0: The sweep and the closure-loop count probe

**Files:**
- Create: `docs/runs/2026-11-15/patches/v012-sweep.patch`, `docs/runs/2026-11-15/scripts/sweep.sh`
- Create: `docs/runs/2026-11-15/patches/v012-loop-icount.patch`, `docs/runs/2026-11-15/scripts/loop-icount.sh`

**Interfaces:**
- Produces:
  - `sweep.sh run <label>`: writes `$RUN_DIR/sweep-<label>.tsv` and copies it to
    `%LOCALAPPDATA%\claude-runs\tatic\v012-sweep\<label>.tsv`. Exit 2 if the result has no `sweep` line; `base-aa`
    must have exactly the line count `base` recorded in `v012-sweep\base.count` (`run base` writes it: `wc -l` of the sorted file; later runs may differ: reported).
  - `sweep.sh diff <a> <b>`: reads the two stable files, prints each changed line as `before -> after`, exit 1 on any
    change.
  - `loop-icount.sh <arm>`: prints the per-iteration instruction count of the direct env-word loop, or `interpreted`.

- [ ] **Step 0: Start the spec and plan.** Set `status: active` in both front matters, run `front_matter_check.sh`,
  fix `ROADMAP.md`'s v0.12 "Spec (draft)", `git add` the three files by path, `git commit -m "docs: the v0.12 spec and plan are active"`.
- [ ] **Step 1: Write the sweep.**
  - The patch edits `crates/tatic/src/jit.rs#prove_install` only: when `TATIC_SWEEP` is set it prints
    `sweep\t{thread name}\t{h:?}\t{kind}\t{installed}\t{dispatch}\t{msg}` to stderr; kind is `Accepted`,
    `Rejected(<Layer>)` or `NotCovered`; msg is the `NotCovered` text, else empty; dispatch is `Curried` if `frag.curried` else `Fast`; an unnamed (`big`)
    thread is keyed by its `Hash` alone.
  - `sweep.sh run` applies the patch, runs
    `TATIC_SWEEP=1 cargo test -j 10 -p tatic --lib jit::tests:: -- proof::tests::baseline:: --nocapture --test-threads=10`
    (`--nocapture` or libtest swallows passing tests' stderr; the second filter adds the baseline and census terms
    `jit::tests::` misses), keeps the `sweep` lines `sort -u`, and reverts the patch in a `trap`.
  - Its header comment says all this (`script_header_check`).
- [ ] **Step 2: Write the count probe.**
  - Subject: the `Direct` loop of `lower_wat.rs#env_word_loops_run_and_match_eval`, not
    `samples::capturing_closure_loop` (`compile_specialised` beta-v-reduces that one to no closure).
  - The patch adds `#[ignore]` tests `closure_loop_direct_icount_20k` and `_200k` to `crates/tatic/src/jit/tests.rs`,
    each calling `JitEngine::new().apply(&s, h, &[7, N])` once, through `apply` so the
    count is the one the gate sees.
  - Asserts are layout-independent: the compiled WAT holds more than one `(func`. Install is printed, never asserted.
  - `loop-icount.sh` builds with the patch (`cargo test --no-run --message-format=json`, the `executable` of the
    `tatic` lib test's `compiler-artifact` line), copies the exe to the run folder, runs
    `icount.ps1 -Runs 5 -Cpu 4 -ExeArgs jit::tests::closure_loop_direct_icount_20k,--exact,--ignored` and the same for
    200k, prints (median 200k − median 20k) / 180,000 (or `interpreted`), and reverts the patch. `icount.ps1` drops the
    exe's output, so it first runs the copied exe once directly (`--exact --ignored --nocapture`) and greps the printed
    install line. Both scripts apply with plain `git apply` and revert with `git apply -R` within one run, on a dirty
    tree (Tasks 7, 10, 11 run them uncommitted).
- [ ] **Step 3: Baselines.** `sweep.sh run base` (`-Name v012-sweep-base`), then `sweep.sh run base-aa`; `sweep.sh
  diff base base-aa` must be empty (a non-empty A/A is a STOP). Then `loop-icount.sh base` (`-Name
  v012-loop-icount-base`).
- [ ] **Step 4: Commit.** `script_header_check.sh`, then
  `git add docs/runs/2026-11-15/patches docs/runs/2026-11-15/scripts docs/runs.md` and
  `git commit -m "docs: the v0.12 sweep and closure-loop count probes"`.

### Task 1: The step-0 spike (scratch worktree, not committed) and its stops

Spec: Left to the builder, step 0 (first paragraph); D8.

**Files:**
- Worktree: `git worktree add ../tatic-v012-spike -b spike/v012-memory HEAD`; all code stays there.
- Create (main tree): `docs/tier-cycle/15-the-jit-and-the-target-machine/38-the-abstract-memory-under-the-work-cap-a-spike.md`
  (the one home for step 0's numbers; Tasks 3 and 5 append to it), `docs/runs/2026-11-15/patches/v012-spike.patch`.
- Modify (main tree): `docs/tier-cycle/README.md` (index line),
  `docs/tier-cycle/15-the-jit-and-the-target-machine/37-an-over-application-row-s-heap-under-the-work-cap.md` (one
  line in its closing conclusion), `docs/runs.md`.

**Interfaces:**
- Produces two recorded outcomes, read by Tasks 5 and 10: **memory** (the `$c0`-shaped law's build + check unpadded
  and with one literal-v1 pad; `doubling_12` with the binders) and **v1** (`accepted under the cap` or `fallback`,
  with the pad binders' cost).

- [ ] **Step 0: Check disk:** `(Get-PSDrive C).Free/1GB`; under 5 GB stop and report, delete nothing.
- [ ] **Step 1: Build the least of D3 and D5 in the worktree:** the five binders, `Class::Mem11`/`Mem20` and their
  constructors in `prog.rs#ctor_list`, the three rows in `wasm.rs#table`, and the source memory continuation for a
  hand-built `Src` (no `parse`). Relax `shape_check`'s `gets` bound in the worktree (the record names slot 2 at width
  2).
- [ ] **Step 2: Measure the `$c0`-shaped law** (spec step 0's record and `Src`), unpadded and with one literal-v1 pad
  (O3's comparison), `-Name v012-spike-c0`. `run.ps1` writes rows to the worktree's `docs\runs.md`: Step 7 copies
  them back.
- [ ] **Step 3: Measure `doubling_12` with the binders** (`gate_work_by_shape`, `--nocapture`, `-Name
  v012-spike-doubling`).
- [ ] **Step 4: STOP if the unpadded `$c0` law or `doubling_12` measures ≥ 2,097,152** (the padded figure is reported; it bears only on Step 6's v1 outcome): report against `gate_work_shape.txt`; nothing lands. A
  STOP in this task keeps the worktree and branch and touches nothing in the main tree (no stash).
- [ ] **Step 5: Build v1 on a toy loop** (one scratch slot written before its `br`): `proof_open` nests a telescope
  of p `V` binders inside `g.binders`' callbacks; the motive's frame is `frame(ya ++ pad)`; `gn` is applied at the
  zeros. Record whether the kernel accepts the motive, and the pad binders' build + check.
- [ ] **Step 6: Decide the v1 outcome.** Accepted under the cap: `v1`, Task 10 builds v1. Over the cap or refused:
  `fallback` with the number or message, reported; Task 10 builds D2's fallback. Neither reachable: STOP, no default.
  Then amend this plan per spec D2 for the outcome (working-tree edit, committed in Task 12 Step 7). `v1`: Task 10
  Step 5's STOP stays (the fallback goes to the user); drop any fallback wording. `fallback`: Step 2's first mutant becomes a loop form that skips the zeroing; delete Task 10's pad seam
  (all it ties to `pad` or O3, spec step 2, the message's `v1 pads`) and the padding-zero check's deletion from
  its Files, Step 3 and Step 5 (the STOP then fires only on a cap overrun); build D2's fallback and add the
  `PARKED.md` v1 entry with its trigger.
- [ ] **Step 7: Write section 38** (numbers, run ids, v1 outcome, whether they leave room: the `Unary` fold into `Mem11` stays deferred or goes to the user), index it, add section 37's line (s1 superseded it,
  ROADMAP's v0.12 block; cite section 38 by its quoted title). Save the patch with new files: `git -C ../tatic-v012-spike add -N .`, then
  `git -C ../tatic-v012-spike diff -- . ':!docs/runs.md' > docs/runs/2026-11-15/patches/v012-spike.patch`. Append
  the worktree's added run rows to the main tree's `docs/runs.md`.
  Run `doc_index_check.sh`.
- [ ] **Step 8: Commit, then remove the worktree.** `git commit -m "docs: the v0.12 step-0 spike, the abstract memory
  and v1 under the work cap (section 38)"`; then `git worktree remove --force ../tatic-v012-spike` (it is dirty),
  `git branch -D spike/v012-memory`, check `git worktree list`.

### Task 2: u1, the source reading moves to `machine/source.rs`

Spec: D4 (u1); Checks, `machine/sim/tests.rs` u1 bullet and Docs check u1.

**Files:**
- Create: `crates/tatic-wasm/src/machine/source.rs`; `crates/tatic-wasm/src/machine.rs` adds `pub mod source;`.
- Unchanged: `machine/statement.rs` keeps `SEnv` and `SrcFn`; `source.rs` does `use super::statement::{SEnv, SrcFn};`
  and `proof/gate.rs` keeps importing them from `statement`.
- Modify: `crates/tatic/src/proof/gate.rs` (delete `Src`, `apply`, `row_term`, `cps_args`, `cps`; `source_fn` calls
  `src_fn`; keeps `parse`, `Reading`, `source_fn`), `crates/tatic-wasm/src/machine/sim/tests.rs` (delete its copy),
  `docs/proven.md`, `docs/TOUR.md`, `docs/runs.md`.

**Interfaces:**
- Produces, in `tatic_wasm::machine::source` (verbatim moves; only `pub` and the derive added):
  - From `gate.rs`: `Src` (add `pub`, derive `Clone, Debug`), `apply`, `cps`; `row_term` and `cps_args` private
    (`row_term` keeps its `Cx::default()` form).
  - New: `pub fn src_fn<'t>(w: Machine<'t>, src: Src) -> Box<SrcFn<'t>>` (the closure from `source_fn`'s last line).

- [ ] **Step 1: Move the code** verbatim and add `src_fn`.
- [ ] **Step 2: Rewrite `machine/sim/tests.rs` onto the shipped `Src`:** delete the copy (the compiler lists
  the helpers); rewrite every `pr(`/`iff(` call site
  (grep) to `Src::Prim`/`Src::If`; `SelfCall(..)` → `Call(None, ..)`, `Callee(p, ..)` → `Call(Some(p), ..)`.
  Hand-written `SrcFn` closures (`unary_source`, `unary_plain`, `unary_guarded`, `wrong_guard`) stay closures.
- [ ] **Step 3: `a_closure_call_with_its_head_evaluated_once_is_rejected` becomes a machine-side mutant:** the positive
  half unchanged; the mutant lowers the head once into parameter slot 0 (dead after the head's call):
  `get(0), Call(1), local.set 0, get(0), konst(32), shr_u, konst(5), get(0), wrap, CallIndirect(1)`, against the
  shipped `Apply` (head twice). Assert `err.contains("but the source calls a function")`.
- [ ] **Step 4: `prove_refuses_a_dynamic_call_against_a_static_one` becomes a machine-side mutant:** a static
  `Call(0)` (hand-built, stack-valid) where the shipped `Apply` dispatches; `err` contains "branches" and "calls", halves swapped.
- [ ] **Step 5: Run** `cargo test -j 10 -p tatic-wasm machine::sim`; all green, including
  `the_probe_built_statement_is_the_inline_one`.
- [ ] **Step 6: Gate and goldens.** `census_gate_work`, `gate_work_by_shape` (`-Name v012-u1-census`, `-shape`) and
  `golden_wat` (`-gw`). Expected: no golden moves (verbatim; any diff is a STOP). `sweep.sh run u1`; `diff base u1`
  empty.
- [ ] **Step 7: Docs.** `docs/proven.md`'s trust list cites `Source::cps`, which never existed: name
  `crates/tatic-wasm/src/machine/source.rs`. `docs/TOUR.md`: the source-reading and `Src::Apply` entries point to
  it.
- [ ] **Step 8: Commit:** `refactor(machine): u1, the source reading moves to machine/source.rs; the sim tests use it`.

### Task 3: The row-application builder for the existing classes

Spec: D3 (one builder). Its own commit after u1, as spec Left to the builder fixes.

**Files:**
- Modify: `crates/tatic-wasm/src/machine/prog.rs` (add `apply_row`; `interp`'s `bin`, `cmp` and `un`, locals built by
  the `binop` closure and by `shape`, call it), `crates/tatic-wasm/src/machine/source.rs` (`cps`'s `Prim`, `If`
  comparator and `Apply`'s `shr_u` guard call it; the inline `choose(dom ..)` constructions go).
- Modify (recorded): `gate_work_census.txt`, `gate_work_shape.txt`; section 38 (append the per-row delta table);
  `docs/runs.md`.

**Interfaces:**
- Produces, in `machine/prog.rs`:

  ```rust
  pub(super) fn apply_row(
      c: &mut Cx, class: Class, op: Expr, dom: Option<Expr>, args: &[Expr],
      pick: &dyn Fn(&Cx, Expr, Expr, Expr) -> Expr, z: Expr,
      k: &dyn Fn(&mut Cx, Expr) -> Expr,
  ) -> Expr
  ```

  The only place a row is applied to popped words (asserts `args.len() == class.pops()`). Task 5 re-signs it on purpose.

- [ ] **Step 1: Write `apply_row`** and route `interp`'s `bin`, `cmp`, `un` through it.
- [ ] **Step 2: Route `cps`** through it.
- [ ] **Step 3: Run** `cargo test -j 10 -p tatic-wasm machine` and the quick gate pass (`-Name v012-builder-gate`).
- [ ] **Step 4: Gate and goldens.** Cap check (`-Name v012-builder-census`, `-shape`). Goldens per Global (run `golden_wat`, `-gw`, if in doubt). Report each row's delta and `doubling_12`'s margin,
  append the table to section 38, record, then `sweep.sh run builder`; `diff u1 builder` empty.
- [ ] **Step 5: Commit** with the per-row deltas in the message (guard loop plus `doc_index_check.sh`):
  `refactor(machine): one row-application builder for the machine and the source reading`.

### Task 4: The derived operand rule

Spec: D3 (derived operand rule); Checks, table step 0.

**Files:**
- Modify: `crates/tatic-wasm/src/machine.rs` (delete `Class::takes_operand`; the operand check in
  `machine.rs#shape`, reached by `shape_check` and `well_formed`, uses the new rule).
- Test: `crates/tatic-wasm/src/wasm.rs` (tests module).
- Modify: `docs/proven.md` (machine bullet), `docs/runs.md`.

**Interfaces:**
- Produces: `impl Row { pub fn reads_operand(&self, k: i64) -> bool { (self.line)(k) != (self.line)(0) } }`.

- [ ] **Step 1: Write the failing test** `wasm.rs#the_operand_rule_admits_exactly_the_four_rows_that_print_it`: 17
  rows; the sorted names with `reads_operand(1)` are `["const", "i32.const", "local.get", "local.set"]`; with
  `fw >= 2`, each row's meaning at operand 0 and 1 is `tatic_kernel::def_eq` iff `!reads_operand(1)` (definitional
  equality, not structural). If a meaning panics at operand 1, report it rather than work around it.
- [ ] **Step 2: Run it** (`cargo test -j 10 -p tatic-wasm the_operand_rule`): FAIL.
- [ ] **Step 3: Implement**, swap the rule in `shape`, delete `takes_operand`.
  `well_formed_rejects_unknown_rows_and_operands_on_binary_rows` keeps its `add 7` refusal.
- [ ] **Step 4: Run** `cargo test -j 10 -p tatic-wasm` and the quick gate pass (`-Name v012-operand-rule-gate`).
- [ ] **Step 5: Docs.** Grep `docs/` for `takes_operand`; add the derived rule to `docs/proven.md`'s machine bullet.
- [ ] **Step 6: Commit:** `refactor(machine): an operand is admitted where the row's line prints it; Class::takes_operand goes`.

### Task 5: The memory binders, the two memory classes and their constructors (no rows)

Spec: D3, D5 (its table of sites); Checks, table step 0; Left to the builder step 0 (binders).

**Files:**
- Modify, at the sites of D5's table: `crates/tatic-wasm/src/machine.rs` (`Class::Mem11` pops 1 pushes 1, `Mem20`
  pops 2 pushes none), `machine/{prog,statement,sim,source}.rs`, `crates/tatic-wasm/src/wasm.rs`.
- Modify: tests that build a memory (`machine.rs`, `machine/loop_tests.rs`, `machine/sim/tests.rs`, whose hand-written
  `SrcFn` closures, `guard_always`/`guard_vacuous` and `on_module`'s `cps` closure follow the new signatures).
- Create: inline `#[cfg(test)] mod tests` in `machine/prog.rs` (it has none).
- Modify: `docs/TOUR.md` (the `machine.rs` entry's "an opaque memory that no row reads", the class term),
  `docs/proven.md`, section 38, both gate-work goldens, `docs/runs.md`.

**Interfaces:**
- Consumes: `apply_row` (Task 3).
- Produces:
  - `pub struct MemMarks { pub mem: At, pub al: At, pub nx: At, pub ld: At, pub st: At }` in `machine/prog.rs`, held
    by `MeaningEnv` (`mem: MemMarks`), `statement.rs#Ctxt`, `sim.rs#Sim` and `SEnv` (`pub mem: MemMarks`, set where `bs` builds
    it); `cps` and `src_fn` read the marks from `e.mem`, never from a new parameter.
  - The existing `Machine::mem(&self, c, r: At) -> Expr` (`prog.rs`) takes the `Mem` mark `mem: At`; its `.mem(`
    callers (Step 2's grep) follow.
  - `apply_row(.., mem: Option<(&MemMarks, Expr)>, .., k: &dyn Fn(&mut Cx, Option<Expr>, Option<Expr>) -> Expr)`: `k`
    gets the pushed word if the class pushes one and the memory if it is a memory class; Task 3's call sites are
    rewritten.
  - `pub type SrcFn<'a> = dyn Fn(&mut Cx, &SEnv, Expr /*mu*/, &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr + 'a`:
    the memory is an `Expr` (after a `store` or `alloc` it is a computed term, not a mark; the receiver `c.mark`s it).
  - `pub fn cps(w: &Machine, e: &SEnv, c: &mut Cx, mu: Expr, s: &Src, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr`;
    `src_fn` keeps its signature and forwards `mu` and `k`.
  - `Ctor::Leaf(Class)` covers the two classes; no new `Ctor` variant.

- [ ] **Step 1: Write the failing test** `prog.rs#tests::ctor_list_has_the_eleven_constructors`
  (`assert_eq!(ctor_list().len(), 11)`). `ctor_list` is private, so the test lives there;
  `machine.rs#call_constructor_types_with_sort_binders` only type-checks and passes at 9 and at 11, so it is not the
  red. Run `cargo test -j 10 -p tatic-wasm ctor_list_has_the_eleven`: FAIL. The two memory-threading mutants wait for
  Task 11 (Spec deviation 3).
- [ ] **Step 2: Grep every site**, three greps: `grep -rn "\.mem(" crates/tatic-wasm/src`, `grep -rn "head_tys"
  crates/tatic-wasm/src`, `grep -rn "x\[4\.\.\]" crates/tatic-wasm/src`.
- [ ] **Step 3: Add the classes and constructors** per D3 (the operator argument type is D3's). Steps 3 and 4 are one compile unit: after Step 4 run `ctor_list_has_the_eleven_constructors`, then `call_constructor_types_with_sort_binders` (one command each): green. `wasm.rs#wasm_rows_are_closed_and_typed`'s exhaustive `match row.class` gets `Mem11` and `Mem20` arms.
- [ ] **Step 4: Thread the binders and the source memory** per D5's table.
- [ ] **Step 5: Run** `cargo test -j 10 -p tatic-wasm`; all green, `the_probe_built_statement_is_the_inline_one`
  included.
- [ ] **Step 6: Gate, goldens, cap stop.** Cap check (`-Name v012-binders-census`, `-shape`), `verdicts_match`
  (`-verdicts`), `golden_wat` (`-gw`). Expected set: spec Checks, step 0. Report
  `doubling_12`, the census total and every `Accepted` row against the previous goldens. **STOP** if `doubling_12` or
  any `Accepted` row reaches the cap.
- [ ] **Step 7: Record and document.** `sweep.sh run binders`, `diff builder binders` empty. Record the goldens,
  re-run both green. Append to section 38 the binders' `doubling_12`, census total and per-row numbers
  (`doc_index_check.sh`). `docs/TOUR.md`. `docs/proven.md`: grep `opaque memory`;
  the memory is `Mem al nx ld st`, bound by the statement, read by no row until Task 11.
- [ ] **Step 8: Commit:** `feat(machine): the abstract memory Mem al nx ld st in the statement, the walk and the source reading; Mem11 and Mem20 (no rows)`.

### Task 6: O2, rename `Entry.arity` to `width` (mechanical)

**Files:**
- Modify: every `Entry { arity` construction and `.arity` read on an `Entry` under `crates/` (not `ir::Func.arity`,
  `CompiledFragment.arity` or `peel`'s arity); `docs/TOUR.md`
  (`Entry / EnvAccess`: "its arity" → "its width").

- [ ] **Step 1: Rename**, letting the compiler list the sites. `Ins::Call`'s doc: "pops the callee's width".
- [ ] **Step 2: Build and test** (the build wrapped, `-Kind probe`, `-Affinity CFF`): `cargo build -j 10 -p tatic-wasm -p tatic --tests`, then
  `cargo test -j 10 -p tatic-wasm`.
- [ ] **Step 3: Commit.** Stage with `git add -u crates docs/TOUR.md docs/runs.md` (path-limited so
  the plan stays out); `refactor(machine): Entry.arity is Entry.width (O2)`.

### Task 7: Step 1, env words as leading slots (f1, x1, y3) and the open direct call

Spec: D1 (its site list and `Params(` list), D4, D7 (step 1); Checks, step 1 bullets; Left to the builder step 1.

**Files:**
- Modify, at D1's sites (and the docs of spec Docs check, step 1): `crates/tatic-wasm/src/machine.rs` (`EnvAccess`;
  delete `shape_check`'s `Params(k >= 1)` and y1 refusals and the `Params(0)` doc and message beside them),
  `machine/{prog,source}.rs`, `print.rs`, `crates/tatic/src/proof/gate.rs` (`width_check` runs in `build` before the
  `source_fn` loop; `pairing` loses its `peel` arity check), `crates/tatic/src/jit/lower_wat.rs`.
- Create: `crates/tatic/src/proof/tests/capturing.rs`, registered in `crates/tatic/src/proof/tests.rs`.
- Tests: every file `grep -rln "Params(\|CallIndirect\|\$ty" crates/` lists (stage by the grep); the `$ty` asserts per
  spec Checks, Printer tests. In `proof/tests/gate.rs`, `gate_big` and `uncompiled` become `pub(super)` (`capturing.rs`
  and Task 11 need them); `forced_fast` stays private.
- Modify: `PARKED.md`, `docs/tier-cycle/15-the-jit-and-the-target-machine/36-what-blocks-the-last-notcovered-rows.md`,
  `crates/tatic/src/proof/tests/baseline.rs` (`VERDICTS`, `BASELINE`), the goldens, `docs/TOUR.md`, `docs/proven.md`,
  `docs/runs.md`.

**Interfaces:**
- Consumes: `Entry.width` (Task 6), the memory-threading `SrcFn` (Task 5).
- Produces:
  - `pub enum EnvAccess { Direct, Pointer }`
  - `fn closure_width(args: usize) -> usize` (args + 1), once in `proof/gate.rs` and once in `jit/lower_wat.rs`; they
    share no code.
  - `fn width_check(store: &TermStore, frag: &CompiledFragment) -> Result<(), String>`: where a position holds a
    source and a record, width = a + |`free_vars`| (`Direct`) or a + 1 (`Pointer`); the error names position and
    width.
  - `fn read_var(rd: &Reading, v: usize) -> Option<Src>`: rules per spec D4, Reading rules; a `Pointer` capture is
    refused until Task 11. It replaces `parse`'s `Var` rule and reads `VarCall`'s head.
  - `fn source_fn<'s>(table, store, h, rec: &Entry, records: &'s [Option<&'s Entry>], pos_of, fast, nest) -> Option<(usize, Box<SrcFn<'s>>)>`
  - `FnCx.env_len: usize` (env-word count for `Direct`, 1 for `Pointer`); the existing field `env: EnvAccess` stays
    (`read` and `SelfCall` use it), so the count must not take that name.
  - `ins_mutate::arg_ranges`: `CallIndirect(w) => w + 1`.
- Traps:
  - `nested`'s clause compares `closure_call_arities(..).last()` (now a width) against `closure_width(MAX_NEST)`, and
    its `Pointer` test is `r.width == closure_width(1)`; a literal `k <= MAX_NEST` lowers the bound from three
    arguments to two (the existing three-argument `nested` assertion in `gate.rs` guards this).
  - The env reads (`local.get $env`, `local.get $e{k}`) in `read` and `SelfCall` become
    `Ins::Row { name: "local.get", operand }` rows (k in a `Direct` record, 0 for `$env`), which print `$p{i}` at this
    task; never a literal `Raw` `local.get 0`. A remaining `Raw` load puts its slot read in a row first.
  - A self call passes slots `0 .. width - a` first.
  - `Apply` passes the env half `wrap(shr_u(head, 32))` to `call_dyn` as the first argument (the head is still read
    twice until Task 10); `rev_slots(arity)` takes the width; `CombinatorCall` drops its closed-only condition (D4).
  - The PAP wrapper (`emit_pap_wrapper`) keeps its old text until Task 8.

- [ ] **Step 1: Write the failing tests in `capturing.rs`.**
  - `a_direct_record_reads_its_capture`: a `Direct` record of width 2 reading its capture is `Accepted` (replaces and
    deletes `gate.rs#a_record_with_an_env_parameter_is_rejected_by_the_shape_check`).
  - `factorial_in_the_pointer_layout_is_accepted`: `compiled(&factorial)` and `with_entry` to factorial moved by hand
    to `Pointer` (env word in slot 0, width 2, parameter reads at 1, the self call pushing `local.get 0` first);
    `gate(..) == Verdict::Accepted`; if `parse` refuses it, see Global (not-met rule).
  - Its machine twin in `machine/sim/tests.rs` (`on_module`, `Rec`, `rec` are private there), the mandatory assert
    (spec step 1): same code, hand-built `Src`; `shape_check`, `prove`, `holds` are `Ok`.
  - `a_direct_width_that_disagrees_with_its_captures_is_rejected_by_pairing`: `oversized`'s fragment with `$c0`'s
    width set to 3 (`ins_mutate::with_record` at its position; `with_entry` edits the entry record only) is
    `Rejected(Layer::Pairing, why)`, `why` naming position and width.
  - `a_width_zero_pointer_record_fails_the_width_check`: factorial's entry `Pointer`, width 0, is
    `Rejected(Layer::Pairing, _)`.
  - `a_capture_gap_reads_by_free_vars_rank`: `\p q r. (\x. x + p + r) 1`; the callee is `Direct` with width 3;
    `Accepted`; `args_swapped` on ranges 0 and 1 is `Rejected`. Build with `try_compile` on the unspecialised term
    (as `env_word_loops_run_and_match_eval` does): `compiled()` beta-v-reduces the redex away.
  - `a_capturing_direct_loop_is_accepted`: `\k n. (rec g m acc = if m <= 0 then acc else g (m - 1) (acc + k))
    n 0`; assert `gate_big(s, h, frag) == Verdict::Accepted` directly (`prove_install` returns a bool and
    routes `NotCovered` to `kernel_verify`); `JitEngine::apply` equals `eval` at k ∈ {-3, 0, 7}, n ∈ {0, 5, 100000}.
    Not a census row (Global, not-met rule).
- [ ] **Step 2: Rewrite the existing tests** as spec Checks, step 1 (the `gate.rs`, `machine/sim/tests.rs`, printer
  and test-helper bullets) gives each one's new expectation. Beyond what the spec says:
  - `a_direct_call_into_a_pointer_record_is_refused` is born in `capturing.rs` (the `gate.rs` one is deleted), on
    `compiled(&tc::let_bound_factorial_10)` with record 0 moved by hand and its caller edited to push `i64.const 0; i32.wrap_i64`
    before the arguments (so only `parse` changes at Task 12); read the layout from a printed record. It
    expects `Verdict::NotCovered(_)` (D1's table: `parse` refuses), no `Rejected`.
  - New in `machine/sim/tests.rs`: `call_dyn_finds_a_pointer_record_with_its_env_word` (`prove` `Ok`, `holds`);
    `a_closure_call_wider_than_every_record_answers_z` exists and keeps `answers_z(.., 2, 0) == (true, true)`.
  - The sim tests' env half ends `shr_u; wrap` (`apply_code`, `a_closure_call_with_its_head_evaluated_*`, Task 2's
    mutant), and that mutant's `CallIndirect(1)` becomes 2, or the walk fails for the wrong reason.
  - `gate_mutants.rs#closure_convention_mutants_are_rejected_on_the_carrying_recursion`: re-derive `pack`, the
    `splice_at` positions and the `get` operands.
  - `lower_wat.rs#a_directly_called_capturing_combinator_takes_its_captures_as_parameters` asserts the `Entry`
    (`Direct`, width 2), not header text (spec Checks, Printer tests).
- [ ] **Step 3: Write the mutants** in `gate_mutants.rs`: `step1_capture_mutants_are_rejected`, on `oversized`'s
  fragment and on factorial's `Pointer` layout, each `Rejected` via `check_frag`, never `NotCovered`, its layer named
  as measured: the env word in the wrong slot; a `Direct` capture read one slot off; a `CallIndirect` operand one
  short.
- [ ] **Step 4: Red:** `proof::tests::capturing` (`-Name v012-step1-red`): FAIL.
- [ ] **Step 5: Implement** in D1's site order. Done when `grep -rn "Params(" crates/` is empty and no doc reads the
  `$ty` family by closure arity.
- [ ] **Step 6: Run the targeted tests:** `cargo test -j 10 -p tatic-wasm`; `proof::tests` (`-Name v012-step1-tests`;
  this also runs `gate_work_by_shape` and all of `gate_mutants`), `jit::`, `testing::ir_fuzz`, and `cargo test -j 10 -p tatic --test compile_fuzz` (`-Name v012-step1-fuzz`), one wrapped run each; a red `compile_fuzz` is real.
- [ ] **Step 7: Measure `oversized`** (flip first, Global): cap check (`-Name v012-step1-oversized`, `-shape`). **STOP** if its build + check is ≥ 2,097,152 (the milestone would read 33 / 7) or if `doubling_12` or another `Accepted` row is; the verdict stop applies.
- [ ] **Step 8: Goldens, `VERDICTS`, `BASELINE`.** Run `golden_wat` and the gate-work tests. Expected set: spec Checks
  "Goldens that move", step 1 and both gate-work goldens with the
  census gaining `oversized`. Report and STOP per Global Constraints, then record. `VERDICTS` reads 32 / 8.
  Re-measure `oversized`'s `BASELINE` row with `print_baseline_rows` (`-Name v012-step1-baseline`) and set it to what
  it measures, no flip assumed; `HELD_OUT` unchanged.
- [ ] **Step 9: Sweep and count.** `sweep.sh run step1`, `diff binders step1`, reported per Global Constraints
  (D1's table names the `Rejected(Shape) -> NotCovered` moves and install flips). Run `loop-icount.sh step1`; report the delta against base (none if base
  printed `interpreted`; then step1 is the reference). A rise is reported, not a stop.
- [ ] **Step 10: Docs**, as spec Checks' stale-claims grep and Docs check, step 1 (section 36, the three `PARKED.md`
  entries; "Direct calls into `Pointer` records" gets Task 12 as trigger). `docs/TOUR.md`: `Entry / EnvAccess` and
  the width-keyed dynamic call. `docs/proven.md` (grep `arity`): spec Trusted base, the items this step introduces
  (Global, Trust record).
- [ ] **Step 11: Commit** (`tour_check.sh` first, stage `docs/TOUR.md`): `feat(gate): env words are leading frame slots (f1, x1, y3); oversized is Accepted`.

### Task 8: t1 wrapper commit

Spec: D7, the wrapper commit.

**Files:**
- Modify: `crates/tatic/src/jit/lower_wat/templates.rs#emit_pap_wrapper` and its doc; the wrapper goldens;
  `docs/runs.md`.

- [ ] **Step 1: Restyle `emit_pap_wrapper`** and its doc.
- [ ] **Step 2: Goldens and sweep.** `golden_wat`, `jit::`. Expected: spec Checks, t1 wrapper (the five PAP goldens,
  wrapper only). Record. Cap check (`-Name v012-t1-wrapper-census`, `-shape`): no gate-work line moves (a move is a
  STOP). `sweep.sh run t1-wrapper`, `diff step1 t1-wrapper` empty.
- [ ] **Step 3: Commit:** `refactor(jit): the partial-application wrapper prints numeric locals (t1)`.

### Task 9: t1 printer commit

Spec: D7, the printer commit.

**Files:**
- Modify: `crates/tatic-wasm/src/print.rs` (`print_func`: `(param i64)` per slot, `(param i32)` for slot 0 of a
  `Pointer` record, one type branch on `EnvAccess`; `print_body` operands numeric), `crates/tatic-wasm/src/ops.rs`
  (`local_get_row`, `local_set_row` print `local.get {k}`, and their docs), `docs/proven.md` (the `$p{i}` format
  claims in the header and bound rationale), `crates/tatic/src/jit/tail_rule_tests.rs`, the 29
  non-`REJECTED` `.wat` goldens, `docs/runs.md`.

- [ ] **Step 1: Update the printer tests:** `print.rs#print_body_shapes` and `call_prints_by_the_tail_rule`:
  change their expected text to the new form, `local.get 0` and `(param i64) (param i64) (param i64)`;
  `cargo test -j 10 -p tatic-wasm print`: FAIL. Also fix every other `$p` pin (`grep -rn '\$p[0-9{]' crates --include=*.rs`;
  a message string is not a pin): no test outside the golden,
  census and `gate_work_*` ones stays red at Task 9.
- [ ] **Step 2: Implement.**
- [ ] **Step 3: Goldens.** The one deliberate exception to Global's golden order (all 29 differ, so an unrecorded run
  only confirms red): run `golden_wat` with `UPDATE_GOLDEN=1` and check with `git diff` that each of the 29
  equals `git show HEAD:<path>` under D7's regex (write it for `sed -E`; the spec's `\d` and unescaped parentheses are
  shorthand); on any mismatch restore the goldens and STOP. The `rejects_*` files and gate-work goldens do not move
  (cap check, `-Name v012-t1-printer-census`, `-shape`). Then `jit::` and `proof::tests`, one wrapped run each.
  `sweep.sh run t1-printer`, `diff t1-wrapper t1-printer` empty.
- [ ] **Step 4: Docs and commit.** `ops.rs` docs, `docs/proven.md`;
  `refactor(print): numeric printed locals with unnamed headers (t1)`.

### Task 10: Step 2, scratch slots, the head once and v1 (D2, D6)

Spec: D2, D6; Checks, step 2 bullets; Left to the builder step 2.

**Files:**
- Modify `crates/tatic-wasm/src/`: `machine.rs` (`Entry::locals()`; `shape_check`'s `gets` bound becomes width + the
  body's instruction count at any depth, `visit_ins`), `machine/statement.rs` (`widen` takes the max of `locals()`
  and each `CallIndirect` operand), `machine/sim.rs` (`pad`, `CallRule.pad`, the pad telescope in `proof_open`, the
  padding-zero check deleted), `machine/source.rs`
  (`Apply` reads the head once, D6), `print.rs` (`(local i64)` per slot in `width .. locals()`; the four unconditional
  locals go).
- Modify `crates/tatic/src/jit/lower_wat.rs` per spec D2, D6 and End-state fit (scratch slots, empty env, head once);
  `emit_wrapping_div` takes `&FnCx` (spec D6), its five slot accesses become rows.
- Modify: `crates/tatic/src/jit/ir.rs` (delete `MAX_NEST` and its `Dispatch` doc mention), `jit/compile.rs` (delete
  `widest_call` and its clause in `build`), `proof/gate.rs` (delete the `MAX_NEST` import, `nested`'s clause and doc),
  `testing/ins_mutate.rs` (`arg_ranges`; new inline `mod tests`), `jit/tail_rule_tests.rs` (takes `print_func`'s
  header).
- Tests: `crates/tatic/src/proof/tests/{modules,loop_form,gate,capturing,gate_mutants,baseline}.rs`,
  `crates/tatic-wasm/src/machine/sim/tests.rs`, `crates/tatic/src/jit/compile/tests.rs`, `crates/tatic-wasm/src/print.rs`.
- Modify: `PARKED.md`, `docs/tier-cycle/15-the-jit-and-the-target-machine/35-unary-closure-calls-nested.md`,
  `docs/TOUR.md`, `docs/proven.md`, the 29 non-`REJECTED` `.wat` goldens and both gate-work goldens, `baseline.rs` if
  `BASELINE` moves, `docs/runs.md`.

**Interfaces:**
- Consumes: Task 1's v1 outcome (`v1`, accepted under the cap: section 38, "The abstract memory under the work cap: a spike"); `EnvAccess`, `closure_width`, `FnCx.env_len` (Task 7).
- Produces:
  - `impl Entry { pub fn locals(&self) -> usize }`: max of the width and 1 + the largest slot any `local.get` or
    `local.set` row names, at any depth.
  - `FnCx { .., next: std::cell::Cell<usize> }` (`Cell` because `node` takes `&FnCx`), `fn take(&self) -> i64`,
    `fn release(&self, s: i64)`; `release` asserts `s` is the last slot taken.
  - `fn pad(e: &Entry, own: bool) -> usize` in `sim.rs`: `locals() - width` if `own` and the code holds a `Br` at any
    depth (`visit_ins`), else 0. `proof_open`'s callee rules (from `cs`) call it with `own = false`, the record's own
    restart rule with `own = true`. It is the test seam: `CallRule`s are locals of `proof_open`'s closures.
  - `CallRule { head, g, bm, bs, law, pad: usize }`: the law is applied to `slots[mc..mc + pad]` after the
    arguments (one rule with a parameter, D2). "Own" is per record, never the module entry or the struct `Entry`.
  - `arg_ranges(before, arity, arities, table)`: same signature and the same partition for plain arguments; D2's
    whole-argument scan with net-stack accounting (mind its `a; b; add; c` counterexample).
- Traps:
  - `dynamic_apply` keeps the raw closure word in its slot and wraps at the read.
  - `pap_env`'s and `push_closure_env`'s stores take their address as `local.get S; wrap` once `$envtmp` is an `i64`
    slot, or the module fails wasm validation.

- [ ] **Step 1: Write the failing tests.**
  - `machine/sim/tests.rs#call_rule_pads_only_records_holding_a_br` (O3), calling `pad` directly: a loopless record
    with a head slot gives 0; a looping record with a scratch slot gives `locals() - width`; the same at a non-entry
    position gives the same.
  - `ins_mutate.rs#tests::arg_ranges_takes_a_closure_call_argument_whole`: a `Call` whose second argument is `node;
    local.set S; local.get S; i64.const 32; i64.shr_u; i32.wrap_i64; arg; local.get S; i32.wrap_i64; call_indirect 2`
    gets that whole sequence as one range, `local.set` included.
  - `ins_mutate.rs#tests::arg_ranges_keeps_a_multi_instruction_plain_argument_split`: a `Call` of arity 2 with
    arguments `a; b; add` and `c` splits `0..3`, `3..4`. A guard (green before and after).
  - The step-2 changes of spec Checks (`modules.rs`, `loop_form.rs` (d) and (d3) to `Layer::Walk`, count still 54,
    the inversions, the printer and header tests), under these names: new
    `modules.rs#a_local_get_past_width_plus_code_is_rejected_by_shape`;
    `gate.rs#a_unary_four_argument_closure_call_nests` (renames and inverts `a_unary_closure_call_past_max_nest_is_not_covered`:
    `nested` and `Accepted`; if its work crosses the cap, pin `NotCovered(over the work budget ..)`; `MAX_NEST` goes anyway);
    `jit/compile/tests.rs#a_generic_unary_module_nests_a_four_argument_call_and_stays_fast` (replaces
    `a_closure_call_past_max_nest_stays_flat`; `widest_unknown_call(&m) == 1`, `m.dispatch == Dispatch::Fast`);
    `machine/sim/tests.rs#a_closure_call_with_its_head_evaluated_once_holds` and `..._evaluated_twice_is_rejected`
    (Task 2's mutant pair per spec step 2: once-lowered code on scratch slot 1 is `Ok`; the twice-lowered half is now
    `Err`); the parameter-slot collision is Step 2's mutant only;
    `baseline.rs#every_function_header_declares_exactly_its_scratch_locals` (renames `every_function_header_declares_the_scratch_locals`:
    `locals() - width` `(local i64)` lines; red until Step 3).
  - `capturing.rs#nested_head_slots_do_not_collide`: `\x. (\f g. f (g 1 2) 3) (\a b. a + b) (\a b. a - b)`,
    built with `try_compile` unspecialised; the entry's two `local.set` operands differ; `Accepted`; `JitEngine::apply`
    equals `eval` at x ∈ {0, 5}.
  - Fixtures that shift: `jit/compile/tests.rs#closure_lines_are_rows`,
    `gate_mutants.rs#a_twice_with_one_closure_call_is_rejected`,
    `closure_convention_mutants_are_rejected_on_the_carrying_recursion` (`pack` loses `extend`), and any
    `capturing.rs` or `step1_capture_mutants_are_rejected` fixture that goes red.
- [ ] **Step 2: Write the mutants:** `gate_mutants.rs#step2_scratch_mutants_are_rejected`, each `Rejected`, layer
  named as measured: a scratch slot read before its write in a loop on
  `tail_recursive_loop_with_if_between_closures_self_call_arg`; the head lowered twice against a source read once; a scratch slot colliding with a parameter.
- [ ] **Step 2b: See Steps 1 and 2 fail** (`-Name v012-step2-red`, one run each): `call_rule_pads`,
  `arg_ranges_takes_a_closure_call_argument_whole`, `every_function_header_declares_exactly`: FAIL. The
  `arg_ranges_keeps_a_multi_instruction_plain_argument_split` guard is green at base.
- [ ] **Step 3: Implement:** the allocator and every scratch user, `locals()`, the header, the `gets` bound, `widen`,
  the head once on both sides, the `MAX_NEST` deletions, and v1 (`pad`, `proof_open`, the padding-zero check's
  deletion).
- [ ] **Step 4: Run the targeted tests:** `proof::tests`, `jit::`, `testing::` (`-Name v012-step2-tests-<n>`, one each),
  `cargo test -j 10 -p tatic-wasm`, and `cargo test -j 10 -p tatic --test compile_fuzz` (`-Name v012-step2-fuzz`).
- [ ] **Step 5: The six loops.** Cap check (`-Name v012-step2-cap-census`, `-shape`), `verdicts_match`
  (`-verdicts`); the six loops of D2 stay `Accepted`. **STOP** if one goes over the cap or is refused by the kernel
  under v1: report it and bring D2's fallback to the user; the verdict stop applies to any other row.
- [ ] **Step 6: Goldens.** Expected: spec Checks "Goldens that move", step 2 (all 29 non-`REJECTED` `.wat` files and
  both gate-work goldens). Report per Global; also report one loopless
  closure-calling row's work delta (e.g. `over_application_if_between_closures`). Then record.
- [ ] **Step 7: Sweep and count.** `sweep.sh run step2`, `diff t1-printer step2`, reported per Global Constraints, with
  every `Curried -> Fast` move (the `dispatch` column) and each term whose code or install moves through the nesting
  (a unary term with a closure call wider than 3 arguments). `loop-icount.sh step2`: report the delta against `step1`.
- [ ] **Step 8: Docs**, as spec Docs check, step 2 (the `MAX_NEST` grep, section 35's "The cap" bullet, two `PARKED.md`
  deletions). `docs/TOUR.md`: `locals()`, scratch slots, head once. `docs/proven.md` (grep `bounds a`, `scratch
  locals`): the bound is width + instruction count; the header declares `width .. locals()`.
- [ ] **Step 9: Commit**:
  `feat(jit): scratch slots past the width, the head lowered once, v1 pads; MAX_NEST goes`.

### Task 11: Step 3, the memory rows, `Record` and `Op` (O1 row handles)

Spec: D3, D4, O1; Checks, step 3 bullets and the `raw(` guard; Left to the builder step 3.

**Files:**
- Modify: `crates/tatic-wasm/src/ops.rs` (row builders for `alloc`, `load`, `store`), `crates/tatic-wasm/src/wasm.rs#table`
  (the rows, `Dom::TOTAL`), `crates/tatic-wasm/src/machine.rs` (`Row` gets a manual `Debug` printing `name`).
- Modify `crates/tatic-wasm/src/machine/source.rs`: `Src<'t>` as below, `CELL_BYTES`, the fallible constructors, one
  `Op` arm in `cps` through `apply_row`.
- Modify `crates/tatic/src/proof/gate.rs`: `parse` builds `Op`, `If`, `Record`; `read_var` and the closure value as spec D4 (Reading rules); delete
  `source_fn`'s row-name list.
- Modify `crates/tatic/src/jit/lower_wat.rs`: `push_closure_env`, the `$env` loads, `i32.const`, `alloc` and
  `pap_env`'s size, alloc and stores become rows.
- Create: `scripts/check/raw_check.sh`, `scripts/check/raw_check_check.sh`.
- Tests: `crates/tatic-wasm/src/wasm.rs`, `crates/tatic/src/jit/op_table_tests.rs`,
  `crates/tatic/src/proof/tests/{gate,capturing,gate_mutants,baseline}.rs`, `crates/tatic/src/testing/ins_mutate.rs`,
  `crates/tatic-wasm/src/machine/sim/tests.rs` (hand-built sources through `Src::op`, `Src::cond`, `Src::apply` with
  `.unwrap()`; `loop_tests.rs` builds no `Src`).
- Modify: the census golden, `baseline.rs` (`VERDICTS`), `CLAUDE.md` (one guard line), `PARKED.md`, sections 36 and
  37, `docs/TOUR.md`, `docs/proven.md`, `docs/runs.md`.

**Interfaces:**
- Consumes: `MemMarks` and the memory-aware `apply_row` (Task 5); `Entry::locals` and the allocator (Task 10).
- Produces, in `machine/source.rs`:
  - `pub const CELL_BYTES: u128 = 8;`
  - ```rust
    #[derive(Clone, Debug)]
    pub enum Src<'t> {
        Param(usize),
        Lit(u128),
        Op(&'t Row, i64, Vec<Src<'t>>),
        If(Box<Src<'t>>, Box<Src<'t>>, Box<Src<'t>>),
        Call(Option<usize>, Vec<Src<'t>>),
        Apply { head: Box<Src<'t>>, args: Vec<Src<'t>>, shr_u: &'t Row, wrap: &'t Row },
        Record { caps: Vec<Src<'t>>, alloc: &'t Row, extend: &'t Row, wrap: &'t Row, store: &'t Row },
    }
    ```
    `cps` reads handles from the variant, never the table by name. `Record` holds no `i32.const` handle: the size is
    the source term `lit(n, CELL_BYTES * caps.len())`, built as `Src::Lit` is (D4).
  - `impl<'t> Src<'t>`: `pub fn op(t: &'t Table, name: &str, operand: i64, args: Vec<Src<'t>>) -> Option<Self>` (`None`
    if the row is missing or `args.len() != row.class.pops()`); `pub fn cond(t: &'t Table, cmp: &str, a: Src<'t>, b:
    Src<'t>, then: Src<'t>, els: Src<'t>) -> Option<Self>` (requires a `Bit` row); `pub fn apply(t: &'t Table, head:
    Src<'t>, args: Vec<Src<'t>>, nest: bool) -> Option<Self>`; `pub fn record(t: &'t Table, caps: Vec<Src<'t>>) ->
    Option<Self>` (looks up `alloc`, `extend`, `wrap`, `store` once). No captures is `Lit 0`, no alloc, extend or
    store (D4), as the lowering's `i64.const 0`.
  - `scripts/check/raw_check.sh [file]` (default `crates/tatic/src/jit/lower_wat.rs`), no allowlist (Global).
- Lowering of a record per spec D3/D4 (`store` at `j * WORD_BYTES`, the lowering's own constant; the walk compares it
  with `CELL_BYTES`); `pap_env` uses the same rows.

- [ ] **Step 1: Write the failing tests.**
  - The step-3 changes of spec Checks (`wasm_rows_are_closed_and_typed`'s name list, the `gate.rs` and `baseline.rs`
    bullets, the op-table wasmtime check, the store-order test), under these names and extras:
  - Task 4's test becomes `the_operand_rule_admits_exactly_the_rows_that_print_it`: 20 rows, sorted list
    `["const", "i32.const", "load", "local.get", "local.set", "store"]`; `alloc` refused.
  - `jit/op_table_tests.rs#memory_rows_agree_with_wasmtime_on_alloc` (spec Checks: `alloc` answers the pointer and bumps it by the size; a store then a load at one address and offset answers the word; stores at offsets 0 and 8 do not interfere).
  - `capturing.rs`: `a_capturing_closure_value_is_accepted` (`\x g. g (\y. x + y)`);
    `record_and_push_closure_env_store_captures_in_one_order` (a `Pointer` record making a closure of two of its own captures: `Accepted`; stores swapped is `Rejected`, layer as measured);
    `a_capturing_pointer_loop_is_accepted` (the second term of `env_word_loops_run_and_match_eval`; not a
    census row, Global not-met rule).
  - `verdicts_match`'s message becomes `"{name}: a Raw line is NotCovered (Goal 5)"`; new
    `baseline.rs#the_capturing_if_row_is_refused_at_its_non_tail_if`, two terms through `uncompiled`:
    `\x. (\g. g 5) ((\x. if 0 < x then (\y. x + y) else (\y. x - y)) x)` has `source_fn` `None` at the refused position
    and `\x. (\g. g 5) ((\x. (\y. x + y)) x)` has `Some` there (Global not-met rule for a layout that differs).
  - `machine/sim/tests.rs` (Spec deviation 3), with `on_module` and hand-written `SrcFn`s:
    `a_return_whose_memory_disagrees_is_rejected` (code `store`s and returns, the source returns the memory unchanged;
    `prove` is `Err`); `a_call_whose_memory_argument_is_dropped_is_rejected` (callee `store`s, the caller's source
    continues with the pre-call memory; `Err`).
  - `ins_mutate.rs#tests::arg_ranges_takes_a_record_argument_whole`: an argument holding a `Record` (`local.set`, the
    `store`s) is one range.
- [ ] **Step 2: Write the mutants:** `gate_mutants.rs#step3_memory_mutants_are_rejected`, on
  `over_application_if_between_closures`, each `Rejected`, never `NotCovered`, layer named as measured: wrong store
  offset; dropped store; a store of another capture's value; wrong load offset; `alloc` size too small; the pack's
  shift changed; an `alloc` with an operand (`Rejected(Shape)`, derived rule). `every_row_has_an_operator_swap_mutant`'s
  filter keeps only `Word` and `Bit` rows.
- [ ] **Step 3: Write the guard.** `raw_check_check.sh` passes temp files: a call inside `emit_wrapping_div` (pass), a
  call outside (fail), only a `fn raw(` definition (pass). Run it: PASS. Run `raw_check.sh` on the real file: FAIL
  (this task's red). `raw` stays (`emit_wrapping_div` uses it).
- [ ] **Step 4: See Steps 1 and 2 fail:** `cargo test -j 10 -p tatic-wasm wasm_rows`, then `capturing` and
  `memory_rows_agree` (wrapped, one each): FAIL (no rows yet).
- [ ] **Step 5: Implement:** the rows (D3, operand in bytes), the source changes (D4), the lowering's rows, `Row`'s
  `Debug`.
- [ ] **Step 6: Run the targeted tests:** `cargo test -j 10 -p tatic-wasm`; `proof::tests`, `jit::`, `testing::`
  (`-Name v012-step3-tests-<n>`), `cargo test -j 10 -p tatic --test compile_fuzz` (`-Name v012-step3-fuzz`);
  `bash scripts/check/raw_check.sh`.
- [ ] **Step 7: The target rows and their stops.** Flip both `over_application` rows first (Global), then cap check (`-Name v012-step3-cap-census`, `-shape`). Re-run `a_unary_four_argument_closure_call_nests`
  and report its build + check (D6: measured at steps 2 and 3); over the cap, pin it `NotCovered(over the work budget
  ..)`.
  - **STOP** if either `over_application` row, `doubling_12` or any other `Accepted` row is ≥ 2,097,152, or per the verdict stop.
  - **STOP** if a comparison is not syntactic (the walk or kernel refuses on a `ld`/`st` mismatch that is no lowering
    bug): bring hypotheses over `al`, `nx`, `ld`, `st` that wasm satisfies (e.g. `ld (nx m n) = ld m`) as statement
    binders, not a concrete heap.
  - **STOP** if either row's `BASELINE` `installs`, `compiled` or `specialised` moves: run
    `cargo test -j 10 -p tatic --lib proof::tests::baseline:: -- baseline_fixture_matches` (`-Name v012-step3-baseline`);
    red here is the STOP, Global's red-allowance does not apply (it does not compare `tree` for a non-held-out row; a
    `tree` move is only reported).
- [ ] **Step 8: Goldens and `VERDICTS`.** Expected: spec Checks "Goldens that move", step 3 (no `.wat`; the six
  allocating goldens are where a move would show, including the PAP ones; only the census gains the two rows).
  Report, STOP per Global Constraints, record. `VERDICTS` reads 34 / 6 / 0.
- [ ] **Step 9: Sweep:** `sweep.sh run step3`, `diff step2 step3`; the two `over_application` rows are the named
  moves.
- [ ] **Step 10: Docs**, as spec Checks' stale-claims grep (including `env_word_loops_run_and_match_eval`'s doc for
  the `Pointer` loop) and Docs check, step 3; the new PARKED entry carries the spec's trigger; delete PARKED "The heap relation on the frame (after v0.8)"; section 37 gains the rows'
  measured-work line. `docs/TOUR.md`: the memory rows, `Record`, `Op`, `Src`. `CLAUDE.md`: one
  `raw_check.sh` line in the form of the other guards. `docs/proven.md`: spec Trusted base, every item not yet written
  (Global, Trust record). `ROADMAP.md`'s v0.12 Done-when is met: say so in the report (tagging is the
  user's).
- [ ] **Step 11: Commit** (guard loop):
  `feat(gate): alloc, load and store rows over the abstract memory; Record and Op in the source reading; both over_application rows Accepted`.

### Task 12: Step 4, y2, direct calls into `Pointer` records

Spec: D4 (y2); Checks, step 4 bullets.

**Files:**
- Modify: `crates/tatic/src/proof/gate.rs` (`parse`'s `CombinatorCall` arm reads a `Pointer` callee; the refusal goes;
  the branch reads the callee record's `EnvAccess`).
- Tests: `crates/tatic/src/proof/tests/capturing.rs`, `crates/tatic/src/proof/tests/gate_mutants.rs`.
- Modify: `PARKED.md`; `docs/TOUR.md` if its `CombinatorCall` note changes; `docs/runs.md`.

- [ ] **Step 1: Write the failing tests.**
  - Task 7's `a_direct_call_into_a_pointer_record_is_refused` becomes `a_direct_call_into_a_pointer_record_is_accepted`:
    `Verdict::Accepted` (its caller pushes `wrap(Record [])`).
  - `a_capturing_combinator_called_directly_and_as_a_value_is_accepted`, through `uncompiled`:
    `\k n. let w = rec g m acc = if m <= 0 then acc else g (m - 1) (acc + k) in w n 0 + (rec f i h = if i <= 0 then h n 0 else f (i - 1) h) 1 w`.
    Assert the record behind `w` is `EnvAccess::Pointer`, the entry's WAT has a `call $c{w}` and a `call_indirect`,
    and `Verdict::Accepted`. If the lowering gives `Direct` or inlines `w`, build the record by hand with
    `with_entry` and report the measured layout.
  - `gate_mutants.rs#step4_dropped_env_word_is_rejected`: the callee's env word dropped from that direct call is
    `Rejected`, layer named as measured.
- [ ] **Step 2: See them fail:** `capturing` (`-Name v012-step4-red`) and `step4_dropped` (`-red-mutant`): FAIL.
- [ ] **Step 3: Implement.**
- [ ] **Step 4: Run and sweep.** `proof::tests` (`-Name v012-step4-tests`), cap check (`-Name v012-step4-census`, `-shape`) and
  `verdicts_match` (`-verdicts`); a verdict-kind move is the verdict stop. Goldens per Global;
  `VERDICTS` stays 34 / 6 / 0. Then the whole package, once: `cargo test -j 10 -p tatic` (`-Name v012-step4-all`); red is real. `sweep.sh run step4`, `diff step3 step4`, reported per Global Constraints.
- [ ] **Step 5: Docs.** Grep `crates/` for stale `NotCovered` claims; `PARKED.md`: delete "Direct calls into
  `Pointer` records".
- [ ] **Step 6: Commit:** `feat(gate): y2, a direct call into a Pointer record reads its env word as a leading argument`.
- [ ] **Step 7: Close the spec and plan** per VERSIONING (leftovers to `PARKED.md` first). Set
  `status: done` in both (the plan carries Task 1 Step 6's amendments), `front_matter_check.sh`, fix `ROADMAP.md`'s v0.12 spec status, `git add` the three
  files by path, `git commit -m "docs: the v0.12 spec and plan are done"`.

## End-state fit

End-state fit: the spec's End-state fit table is the authority (what each change replaces and deletes).

Plan-only ordering: the builder lands before the operand rule and the binders, and the operand rule before the memory
classes, so `reads_operand` is the rule the new rows meet.

## Spec deviations

1. **The third `Params(1)` test site** is in `lower_wat.rs#env_word_loops_run_and_match_eval`, not in
   `a_directly_called_capturing_combinator_takes_its_captures_as_parameters`.
2. **`factorial_in_the_pointer_layout_is_accepted` lives in `proof/tests/capturing.rs`**, not `proof/tests/gate.rs`
   as the spec's Checks say: `gate.rs` is at its size limit.
3. **The two memory-threading mutants are added by the plan, in Task 11**: the spec lists none; before `store` a
   dropped memory is the same term.
4. Fixed in the spec, not deviations: D2's argument ranges, the O3 pad check as a unit test (step 2), and step 1's
   16 goldens as a union.

## Calls this plan made

- Names the spec leaves open: `apply_row`, `MemMarks`, `Row::reads_operand`, `closure_width`, `width_check`,
  `read_var`, `Src::op`/`cond`/`apply`/`record`, `CELL_BYTES`, `CallRule.pad`, `FnCx::take`/`release`, the new test
  names and section 38's slug.
- `SEnv` gains `mem: MemMarks`; `SrcFn` takes the memory `mu: Expr` and continues with `(value, memory)` (Task 5).
- `Ctor::Leaf(Class)` covers `Mem11` and `Mem20`, no new `Ctor` variant; the allocator uses `Cell<usize>`.
- `Record` carries no `i32.const` handle: its size is a source `Lit` (spec D4).
- A STOP leaves the work stashed, not committed, so your choice stays open.

## Review log

- Eight rounds on the first draft (30444ce) did not converge (it predicted outcomes). The rewrite runs, reports and
  STOPs outside the spec's Checks list.
- Rewrite rounds (findings, material, skipped): 1: 33, 1, 3. 2: 24, 6, 0. 3: 32, 1, 1. 4: 19, 3, 2. 5: 25, 3, 0. 6: 24, 0, 8 (log kept by instruction).
