---
status: draft
---

# Capturing closures through the gate Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `oversized_source_with_a_shrinking_step`, `over_application_if_between_closures` and
`over_application_if_between_closures_of_params` go from `NotCovered` to `Accepted` (34 / 6 / 0). The JIT then
models the closure environment on both sides. A direct record's env words are its leading parameters. An allocated
record is allocated, stored and loaded through modelled rows over an abstract memory `Mem al nx ld st`, which the
source threads exactly as the machine does.

**Architecture:**
- `Entry.arity` becomes `Entry.width`: env words first, then the parameters. `EnvAccess` becomes `Direct | Pointer`.
- `CallIndirect(w)`'s operand is the callee's width.
- Scratch locals become frame slots past the width. `Entry::locals()` derives them, and one allocator hands them out.
- v1 pads a looping record's induction hypothesis.
- Three memory rows (`alloc`, `load`, `store`) are applied through one row-application builder, shared by the
  machine and the source reading.
- The source reading moves to `tatic-wasm`'s `machine/source.rs` (u1). It gains `Op`, `If(cond, then, else)`,
  `Record` and captured-variable reads.

**Tech Stack:** Rust workspace (`tatic`, `tatic-wasm`, `tatic-kernel`); Church bit-vector circuits in the kernel; wasmtime
for the golden, op-table and differential legs.

**Spec:** `docs/superpowers/specs/2026-11-15-capturing-closures-through-the-gate-design.md`. It was approved with O1
(row handles), O2 (rename to `width`, step 1's first commit) and O3 (pads only on records whose code holds a `Br`).
Every "D*n*" and "Checks" below refers to that spec. Where this plan names something the spec leaves open, it says so
under "Calls this plan made".

## Global Constraints

- `MAX_GATE_WORK` = 2^21 = 2,097,152 (build + check, `tatic_kernel::work()`). It never changes in this plan.
- `proof/tests/baseline.rs#VERDICTS`:
  - 31 `Accepted`, 9 `NotCovered` and 0 `Rejected` until a task moves a row;
  - 34 / 6 / 0 from Task 11 on;
  - 33 / 7 if `oversized` stops at Task 7, and only by the user's decision.
- Goldens move only as each task's "Goldens" line says. Record them with `UPDATE_GOLDEN=1` only after the diff
  matches that list. The goldens are the 34 `.wat` files under `crates/tatic/tests/golden/` (29 non-`REJECTED`, 5
  `rejects_*`), `gate_work_census.txt` and `gate_work_shape.txt`.
- Printed lines, exactly:
  - `call $alloc`, `i64.load offset={k}`, `i64.store offset={k}` (k in bytes), `i32.const {n}`;
  - `call_indirect (type $ty{w})` (w = width);
  - from Task 9 on, `local.get {i}` / `local.set {i}`;
  - headers `(param i64)` per slot, `(param i32)` for slot 0 of a `Pointer` record, and from Task 10 on
    `(local i64)` per slot `width .. locals()`.
- Memory head binders, after `N gn R z`, in this order:
  - `Mem : Sort0`;
  - `al : Mem -> V -> V`;
  - `nx : Mem -> V -> Mem`;
  - `ld : Mem -> V -> V -> V` (memory, address, offset);
  - `st : Mem -> V -> V -> V -> Mem` (memory, address, offset, value).
- Row meanings under `\Mem al nx ld st`:

  | row | class | meaning |
  |---|---|---|
  | `alloc` | `Mem11` | `\n mu. (al mu n, nx mu n)` |
  | `load` | `Mem11` | `\a mu. (ld mu a k, mu)` |
  | `store` | `Mem20` | `\a v mu. st mu a k v` |

  k is the row operand, passed unscaled as its own literal word.
- Capture layout:
  - captures are in `jit::shape::free_vars` order;
  - capture j sits at byte offset 8j of a block of 8·|caps| bytes;
  - `Record([])` is `Lit 0`;
  - the 8 is one named constant of the reading, `CELL_BYTES` in `machine/source.rs`.
- The source reading never reads an `Ins` list. `Reading` reads a position's `EnvAccess` and width, never its code.
- From Task 11 on, the only `raw(` calls left in `crates/tatic/src/jit/lower_wat.rs` are inside `emit_wrapping_div`.
  `templates.rs` stays text.
- Every commit passes these guards before it lands:
  - always, as a loop (a brace-expanded `bash a b c` runs only the first script):
    `for c in cite tour size test_placement layout front_matter stack_literal catch_unwind; do bash scripts/check/${c}_check.sh || { echo "GUARD FAILED: $c"; exit 1; }; done`
    (a bare `|| break` ends the loop with status 0, so a failed guard would read green);
  - when the commit touches the findings index: `bash scripts/check/doc_index_check.sh`;
  - when it touches dated scripts: `bash scripts/check/script_header_check.sh`.

  `lower_wat.rs` (773 lines) and `machine/prog.rs` (570) grow in Tasks 10 and 11. If `size_check` would fail, a purely
  mechanical in-file split (a tests block to `foo/tests.rs`) is done inline as its own commit. A split that moves a
  module boundary is reported to the user as a Decide item before it is made (spec: it authorises no split).
  `proof/tests/gate.rs` is 935 lines, so new gate tests go in the new `crates/tatic/src/proof/tests/capturing.rs`.
- **Commit procedure** (each task's commit step says only which message and which extra files):
  1. run the guard loop above;
  2. `git diff --stat`, then `git add <the task's Files> docs/runs.md` by explicit path, plus every other file the
     task's docs grep changed (named in the commit message);
  3. `git commit`.

  Never `git add -A`. The spec and plan files are staged only in Task 0 Step 0 and Task 12 Step 6; stashes and
  worktree artifacts never. `docs/runs.md` (and any curated `docs/runs/2026-11-15/` rows) is staged from Task 1 on,
  because each `run.ps1` call appends a row there; those rows are the evidence for each stop and each per-row number.
- **Trust record.** A task whose change falsifies a claim in `docs/proven.md`'s trust list (the "machine as a model",
  "registry pairing" and "function scaffolding" bullets, ~:373-393) edits it in the same commit and greps the old
  wording first. Tasks 4, 5, 7, 9, 10 and 11 carry the content (their Docs steps); the spec's Trusted base section
  is the source.
- Sweep labels and their predecessor (each diff is against the predecessor): `base`, `base-aa` (the A/A against
  `base`; later diffs stay against `base`), `u1` (base), `builder` (u1),
  `binders` (builder), `step1` (binders), `t1-wrapper` (step1), `t1-printer`
  (t1-wrapper), `step2` (t1-printer), `step3` (step2), `step4` (step3). Tasks 4 and 6 have no sweep: the operand
  rule is inside step 0 (the spec requires the sweep after the u1, builder and t1 commits and after each step), and
  the binders sweep diffs against `builder`. A diff line whose key
  (test thread name or `Hash`) exists on one side only is a test rename or addition: reported, never a STOP, even
  where "any move is a STOP" (Tasks 10 and 11 rename and add tests in `baseline.rs`). Every sweep and count
  runs through `run.ps1`; `sweep.sh run <label>` also copies its result to
  `%LOCALAPPDATA%\claude-runs\tatic\v012-sweep\<label>.tsv`, and `sweep.sh diff <label-a> <label-b>` reads those.
- Filters: `proof::tests::gate::` does not match the sibling module `gate_mutants`, but it does run
  `gate_work_by_shape`; the quick gate pass is `proof::tests::gate:: -- --skip gate_work_by_shape`. A bare
  `proof::tests::gate` also runs all of `gate_mutants`.
- Commands:
  - targeted tests: `cargo test -j 10 -p <crate> <filter>`. cargo takes ONE positional filter before `--`; further
    filters go after it (`cargo test -p tatic --lib jit::tests:: -- proof::tests::baseline:: --nocapture`). A step
    that lists several filters or targets means one command, and one `run.ps1` run with its own `-Name`, each;
  - **The wrapper rule (stated here only).** Every `-p tatic` test run goes through
    `run.ps1 -Kind gate -Name v012-<task>-<what> -Affinity CFF`, quick filters included: `jit::` holds wasmtime
    differential legs, `proof::tests` holds the gate-work tests and `print_baseline_rows`, and a bare `cargo test`
    has no memory cap. A step gives only the `<what>` (`-Kind` is `probe` for the sweep and count probes); every
    `run.ps1` call carries `-Affinity CFF` even where a step abbreviates it. A `-p tatic-wasm` run goes direct; if
    the first one takes over a minute, the rest go through the wrapper. Run it from bash:

    ```bash
    powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate|probe -Name <name> -Affinity CFF \
      -Command "cargo test -j 10 ..."
    ```

  - `golden_wat` is `--test golden_wat` (a `--lib` filter never reaches it and passes vacuously);
  - the gate-work tests take `-- --nocapture` (their lines are `println!`). `census_gate_work` prints only the
    census rows (`census_work <name> ..`; the census has `doubling_d4`, not `doubling_12`). `doubling_12` is printed
    only by `proof::tests::gate::gate_work_by_shape` (`gate_work doubling_{8,10,11,12} ..`). Every cap check
    ("`doubling_12` or any `Accepted` row at or over the cap") therefore runs both, each as its own command, and reads
    the printed lines, since the golden diff fails the test only at its end.
- "See it fail": a compile error naming the missing type, enum arm or method counts as red for a step that adds one.
  A pure refactor (Tasks 3, 6, 8) has no red step: existing tests cover it.
- Never let python read stdin. Write a script to a file and run `python -P f.py < /dev/null`, and avoid python if not
  needed.
- **STOP** means:
  1. Halt the task.
  2. Leave the tree as the step says, by one procedure only: `git add` the task's new untracked files by explicit
     path, then `git stash push -- crates docs scripts PARKED.md CLAUDE.md ROADMAP.md ':!docs/runs.md' ':!docs/runs' ':!docs/superpowers'` (the
     task's tracked and newly added paths; the spec, the plan and the run rows stay out, so the plan's amendments and
     the rows survive the stash). Never `git checkout -- .` (it wipes the run rows in
     `docs/runs.md` and the doc edits), never `git stash -u`. A step that says "revert the
     named commit" does that instead. Quote the numbers in the report, since a stash is not the record.
  3. Report to the user: which stop fired, the number (build + check per row, or the verdict and message), and the
     options the spec names.
  4. Wait.

  No row is shrunk to fit and no stop is taken silently.
- Every task ends green:
  - `VERDICTS` holds, with only the task's target rows moved;
  - the sweep shows no unlisted move, run with `bash docs/runs/2026-11-15/scripts/sweep.sh` from Task 0, after the
    u1, builder and t1 commits and after each step;
  - the gate-work diff is reported per row (build + check), with `doubling_12`'s margin read against
    `gate_work_shape.txt`.

  Any `VERDICTS` row outside the targets that changes kind is a STOP. Every sweep diff follows the spec's rule (Checks,
  sweep bullet): a STOP is an `Accepted -> other` move, a new `Rejected`, a term that stops installing, or a
  `BASELINE` move outside the targets; at u1, builder, binders and both t1 commits any move at all is a
  STOP (those diffs are expected empty). A `NotCovered -> Accepted` move of a term outside `VERDICTS` is never a
  STOP at steps 1 to 4: the report lists each one. The named moves are step 1's (Task 7 Step 9), step 2's
  `Curried -> Fast` and step 3's two `over_application` rows; step 4's expected diff is none, any such move listed.
  Any golden outside the expected list is a STOP, and so is a target that does not move. So is a gate-work run that shows `doubling_12` or any `Accepted` row at or over
  2,097,152 (the spec's per-step stop): stash by the STOP procedure and report the number. `doubling_12` is not a
  `VERDICTS` row (only `gate_accepts_the_fragment_table` pins it), and a cap crossing can read as an expected golden
  diff while the goldens are red, so each task that reads the gate-work goldens checks this explicitly.

## Review Focus

Each is pinned by a named test (the task says which):

1. A `Pointer` record of width 0 with a source: `Rejected(Pairing)`, no panic, no underflow (Task 7).
2. A capture list with a gap (`free_vars` = `[0, 2]`): `Accepted`, and the swapped-argument mutant `Rejected` (Task 7).
3. A capturing direct loop: `Accepted` (Task 7).
4. Two live head slots, a closure call inside a closure call's argument: the allocator hands the inner call another
   slot (Task 10).
5. A capturing `Pointer` loop: `Accepted`, or the refusal named (Task 11).

---

### Task 0: The sweep and the closure-loop count probe

**Files:**
- Create: `docs/runs/2026-11-15/patches/v012-sweep.patch`
- Create: `docs/runs/2026-11-15/scripts/sweep.sh`
- Create: `docs/runs/2026-11-15/patches/v012-loop-icount.patch`
- Create: `docs/runs/2026-11-15/scripts/loop-icount.sh`

**Interfaces:**
- Produces:
  - `sweep.sh run <label>`: writes `$RUN_DIR/sweep-<label>.tsv` and copies it to
    `%LOCALAPPDATA%\claude-runs\tatic\v012-sweep\<label>.tsv` (the stable path; Global Constraints lists the labels).
    It fails (exit 2) if the result has no `sweep` line. The first run (`base`) records its line count N in
    `%LOCALAPPDATA%\claude-runs\tatic\v012-sweep\base.count`; a later label with fewer than N lines also exits 2, and
    `base-aa` must have exactly N (a test list cannot give the number of terms a test reaches, so the threshold is
    the `base` count, not a computed one).
  - `sweep.sh diff <label-a> <label-b>`: reads the two stable files, prints each changed line as `before -> after` and exits 1 on any change.
  - `loop-icount.sh <arm>`: prints the per-iteration instruction count of the direct env-word loop. The spec
    requires the A/B at steps 1 and 2 only (Risks), so the `Pointer` loop gets no probe: it stays `interpreted`
    through step 2, and a `Pointer` count can be added when it first installs.

Steps:

- [ ] **Step 0: Start the spec and the plan.**
  - Set `status: active` in both front matters (spec `docs/superpowers/specs/2026-11-15-capturing-closures-through-the-gate-design.md`
    and this plan), run `front_matter_check.sh`, then
    `git add docs/superpowers/specs/2026-11-15-capturing-closures-through-the-gate-design.md docs/superpowers/plans/2026-11-15-capturing-closures-through-the-gate.md`
    and `git commit -m "docs: the v0.12 spec's arg_ranges wording; the v0.12 spec and plan are active"`. The spec carries an
    uncommitted edit today, and the plan is untracked.
- [ ] **Step 1: Write the sweep patch.**
  - `v012-sweep.patch` edits `crates/tatic/src/jit.rs#prove_install` only. When `std::env::var_os("TATIC_SWEEP")`
    is set, it prints `sweep\t{thread name}\t{h:?}\t{kind}\t{installed}\t{dispatch}` to stderr.
  - kind is `Accepted`, `Rejected(<Layer>)` or `NotCovered`.
  - dispatch is `Curried` if `frag.curried`, else `Fast` (`CompiledFragment.curried`, set in `lower_wat.rs:323`
    from the module's `Dispatch`; `prove_install` has `frag`). Task 10 Step 7 diffs this column to list every move
    from `Curried` to `Fast`.
  - A term run on an unnamed thread (a `big` thread) is keyed by its `Hash` alone.
  - `sweep.sh run` does the following:
    1. `git apply` the patch;
    2. run `TATIC_SWEEP=1 cargo test -j 10 -p tatic --lib jit::tests:: -- proof::tests::baseline:: --nocapture --test-threads=10`
       (cargo takes one positional filter, so the second goes after `--`; `--nocapture`: libtest swallows a passing
       test's stderr, so without it no `sweep` line reaches the script; the second filter adds the baseline/census
       terms, which `jit::tests::` alone does not reach, so an install flip of `oversized` or an `over_application`
       row shows in the diff);
    3. take the stderr lines that start with `sweep`, `sort -u` them, and write them to the run folder;
    4. `git apply -R` the patch, always (a `trap`).
  - The header comment states all of this (`script_header_check`).
- [ ] **Step 2: Write the count probe.**
  - `samples::capturing_closure_loop` is the wrong subject: `compile_specialised` beta-v-reduces its literal
    application before the IR builder (`support/samples.rs:45-57`), so its code holds no closure and the count would
    stay flat. The probe uses the `Direct` env-word loop of `lower_wat.rs#env_word_loops_run_and_match_eval`, which
    keeps its env word after specialisation.
  - `v012-loop-icount.patch` adds two `#[ignore]` tests to `crates/tatic/src/jit/tests.rs`,
    `closure_loop_direct_icount_20k` and `closure_loop_direct_icount_200k`. Each builds the term with
    `samples::source` and calls `let h = ..; JitEngine::new().apply(&s, h, &[k, N])` once with k = 7 (bind `h`
    first: `&s` and `&mut s` in one call is E0502). It compiles through `JitEngine::apply`, never `compiled()` or
    `try_compile` alone, so the count is the one the gate sees.
  - Asserts, independent of the `Entry` layout (the patch is written once against base and must still compile after
    Tasks 6 and 7, which rename `arity` and delete `Params`): the compiled WAT text holds more than one `(func`
    definition, so the probe cannot silently measure a closure-free loop. Whether the term is installed is never
    asserted: after a first `apply` each test prints `installed=<stats.interpreted == 0>`, and `loop-icount.sh` prints
    `interpreted` for any term where it is false. The term is `NotCovered` at base, so it may run in the interpreter
    (`eval::apply_term`, not compiled code); a term printed `interpreted` gets no delta, and its first compiled count
    (expected at Task 7) is the reference for the next step.
  - `loop-icount.sh` builds the test exe with the patch applied (`cargo test --no-run --message-format=json`; the
    exe path is the `executable` of the `compiler-artifact` line for the `tatic` lib test), then copies it to the run
    folder.
  - It runs `icount.ps1 -Runs 5 -Cpu 4 -ExeArgs jit::tests::closure_loop_direct_icount_20k,--exact,--ignored` and the
    same for `200k`, and prints (median 200k − median 20k) / 180,000. The subtraction cancels compile, gate and
    start-up.
  - It reverts the patch.
- [ ] **Step 3: Take the baselines.**
  - Run `sweep.sh run base` through `run.ps1 -Kind probe -Name v012-sweep-base`, then `sweep.sh run base-aa`
    through `run.ps1 -Kind probe -Name v012-sweep-base-aa` (two labels, so the second run does not overwrite the
    first's stable file).
  - `sweep.sh diff base base-aa` must print nothing (the A/A). A non-empty A/A is a STOP: report the lines.
  - The expected verdict counts: `VERDICTS` is 31 `Accepted` / 9 `NotCovered` / 0 `Rejected` (40 rows). The census
    golden has 31 lines at base (`census_gate_work` skips every row not `Accepted`), 32 after Task 7 (`oversized`)
    and 34 after Task 11 (the two `over_application` rows).
  - `golden_wat` is a separate integration target (`crates/tatic/tests/golden_wat.rs`), so a name filter on
    `-p tatic --lib` matches nothing. Its command everywhere in this plan is
    `cargo test -j 10 -p tatic --test golden_wat` (wrapped, like every `-p tatic` run).
  - Run `loop-icount.sh base` through `run.ps1 -Kind probe -Name v012-loop-icount-base`.
- [ ] **Step 4: Commit.**
  - Check `git diff --stat`, then run `layout_check.sh` and `script_header_check.sh`.
  - Run `git add docs/runs/2026-11-15/patches docs/runs/2026-11-15/scripts docs/runs.md` (only the files this task
    created or the wrapper's rows), then `git commit -m "docs: the v0.12 sweep and closure-loop count probes"`.

### Task 1: The step-0 spike (scratch worktree, not committed) and its stops

**Files:**
- Worktree: `git worktree add ../tatic-v012-spike -b spike/v012-memory HEAD`. All code changes stay there.
- Create (main tree): `docs/tier-cycle/15-the-jit-and-the-target-machine/38-the-abstract-memory-under-the-work-cap-a-spike.md`
- Create (main tree): `docs/runs/2026-11-15/patches/v012-spike.patch`, the worktree's diff kept as the record.
- Modify (main tree): `docs/tier-cycle/README.md`, the index line for section 38. Tasks 3 and 5 append their
  measurements to section 38 (see their Step lines); it is the one home for step 0's numbers (spec Docs check).
- Modify (main tree): `docs/tier-cycle/15-the-jit-and-the-target-machine/37-an-over-application-row-s-heap-under-the-work-cap.md`,
  one line in its closing conclusion.
- Modify (main tree): `docs/runs.md` (the recorded runs' rows).
- A STOP in this task keeps the worktree and the branch, quotes the numbers, and touches nothing in the main tree:
  Global Constraints' stash procedure does not apply, and Step 8's cleanup is not reached.

**Interfaces:**
- Consumes: nothing.
- Produces two recorded outcomes:
  - **memory**: the `$c0`-shaped law's build + check, without pads and with one literal-v1 pad, and `doubling_12`'s
    build + check with the binders;
  - **v1**: `accepted under the cap` or `fallback`, with the pad binders' cost.

  Tasks 5 and 10 read them.

Steps:

- [ ] **Step 0: Check disk.** Run `(Get-PSDrive C).Free/1GB` before creating the worktree (a cold worktree build
  writes a full `target` dir). Under 5 GB: stop and report; delete nothing without asking (LONG_RUNS.md).
- [ ] **Step 1: Build the least of D3 and D5 in the worktree.**
  - The five head binders (Global Constraints) and `Class::Mem11` and `Class::Mem20`.
  - Their constructors in `prog.rs#ctor_list`.
  - The three rows in `wasm.rs#table`.
  - The source memory continuation in a hand-built `Src` path. It needs no `parse`.
- [ ] **Step 2: Measure the `$c0`-shaped law.**
  - The record: two parameters, then `i32.const 16`, `alloc`, `extend`, `local.set 2`, the stores of both
    parameters at offsets 0 and 8 (each through `local.get 2; wrap`), then the packed word.
  - Pair it with a hand-built `Src`, unpadded.
  - Measure it again with one literal-v1 pad binder (O3's comparison).
  - Relax `shape_check`'s `gets` bound in the worktree for both spikes (this record names slot 2 at width 2).
  - Run both through `run.ps1 -Kind probe -Name v012-spike-c0`. `run.ps1` writes its row to the current toplevel's
    `docs\runs.md`, so a run from the worktree writes the worktree's copy: Step 7 copies the rows back.
- [ ] **Step 3: Measure `doubling_12` with the binders.**
  - Run `gate_work_by_shape`'s `doubling_12` line through `run.ps1 -Kind probe -Name v012-spike-doubling`.
- [ ] **Step 4: STOP if the memory is at or over the cap.**
  - The test: either the `$c0` law or `doubling_12` measures ≥ 2,097,152.
  - Report both numbers against `gate_work_shape.txt`'s `doubling_12` (0.755 of the cap) and ask the user. Nothing
    lands.
- [ ] **Step 5: Build v1 on a toy loop and measure it.**
  - The loop record has one scratch slot, written before its `br`, with the `gets` bound relaxed in the worktree.
  - `proof_open` nests a telescope of p `V` binders inside `g.binders`' callbacks. The motive's frame is
    `frame(ya ++ pad)`, and `gn` is applied at the zeros.
  - Record two things: whether the kernel accepts the motive, and the pad binders' build + check.
- [ ] **Step 6: Decide the v1 outcome.**
  - **Accepted under the cap**: record `v1`. Task 10 builds v1.
  - **Over the cap, or refused**: record `fallback` with the number or the kernel's message, and report it. Task 10
    builds D2's fallback.
  - **Neither outcome reachable** (the spike cannot be built to either): STOP and report what blocked it. There is no
    default.
  - Once an outcome is recorded, amend Task 10 in this plan file (a working-tree edit, committed with Task 12 Step 6): delete the branch not taken everywhere
    it is written (every v1, `pad` and fallback mention in the Goal bullet, Task 10's Files, Interfaces (`pad`,
    `CallRule`), Steps 1, 2, 3, 5 and 6, the End-state fit rows for scratch slots and v1 pads, and the O3 pad
    deviation (Spec deviation 6)) and fix Step 1's expected layers and Step 2's mutants to the chosen path, so the
    executor of Task 10 never reconstructs the other path from the spec. Under the fallback the `pad` function, its
    unit test (`call_rule_pads_only_records_holding_a_br`) and deviation 6 go; Task 12 Step 6's commit carries the
    amendments.
- [ ] **Step 7: Write section 38 and its index line.**
  - Section 38 holds the numbers, the run ids and the v1 outcome.
  - Index it in `docs/tier-cycle/README.md`.
  - Add one line to section 37's closing conclusion: s1 superseded it (ROADMAP's v0.12 block), see section 38.
  - Save the patch with new files included: `git -C ../tatic-v012-spike add -N .`, then
    `git -C ../tatic-v012-spike diff -- . ':!docs/runs.md' > docs/runs/2026-11-15/patches/v012-spike.patch`.
  - Copy the spike's run rows into the main tree: the lines the worktree's `docs/runs.md` has beyond HEAD's
    (`git -C ../tatic-v012-spike diff -- docs/runs.md`) are appended to the main tree's `docs/runs.md`.
  - Run `cite_check.sh`, `doc_index_check.sh` and `layout_check.sh`.
- [ ] **Step 8: Commit, then remove the worktree.**
  - Run `git add <this task's Files, by explicit path>`, then `git commit -m "docs: the v0.12 step-0 spike, the abstract memory and v1 under the work cap (section 38)"`.
  - Then, with the patch and the rows already saved (the worktree has modified and untracked files, so a plain remove
    refuses): `git worktree remove --force ../tatic-v012-spike`, `git branch -D spike/v012-memory`, and verify with
    `git worktree list`. The patch is the record.

### Task 2: u1, the source reading moves to `machine/source.rs`

**Files:**
- Create: `crates/tatic-wasm/src/machine/source.rs`
- Modify: `crates/tatic-wasm/src/machine.rs` (add `pub mod source;` beside `pub mod sim;`)
- Unchanged: `crates/tatic-wasm/src/machine/statement.rs` stays the home of `SEnv` and `SrcFn` (`SEnv` is used by
  `choose`, `call`, `call_dyn` and `bs`; `SrcFn`, :88, is the type `bs` and `ModEntry` take). Neither moves;
  `source.rs` imports both (`use super::statement::{SEnv, SrcFn};`) and `proof/gate.rs`'s import line (:17) keeps
  `SEnv, SrcFn` from `statement` and adds `machine::source::{src_fn, Src, ..}`.
- Modify: `crates/tatic/src/proof/gate.rs:64-76,144-207,216-229` (delete `Src`, `apply`, `row_term`, `cps_args`, `cps`;
  `source_fn` calls `src_fn`)
- Modify: `crates/tatic-wasm/src/machine/sim/tests.rs` (delete the copy at :7-115)
- Modify: `docs/proven.md:396`, `docs/TOUR.md` (the source-reading and dynamic-call entries), `docs/runs.md`

**Interfaces:**
- Produces, in `tatic_wasm::machine::source` (verbatim moves; only `pub` and the derive are added):
  - `#[derive(Clone, Debug)] pub enum Src { Param(usize), Lit(u128), Prim(&'static str, Box<Src>, Box<Src>), If(&'static str, Box<Src>, Box<Src>, Box<Src>, Box<Src>), Call(Option<usize>, Vec<Src>), Apply(Box<Src>, Vec<Src>) }`
  - `pub fn apply(head: Src, args: Vec<Src>, nest: bool) -> Src`
  - `pub fn cps(w: &Machine, e: &SEnv, c: &mut Cx, s: &Src, k: &dyn Fn(&mut Cx, Expr) -> Expr) -> Expr`
  - `pub fn src_fn<'t>(w: Machine<'t>, src: Src) -> Box<SrcFn<'t>>`
  - `row_term` and `cps_args` stay private, and `row_term` keeps its `Cx::default()` form.

Steps:

- [ ] **Step 1: Move the code.** Move `Src`, `apply`, `row_term`, `cps_args` and `cps` verbatim, and add `src_fn`
  (the closure now in `source_fn`'s last line). `proof/gate.rs` keeps `parse`, `Reading` and `source_fn`.
- [ ] **Step 2: Rewrite `machine/sim/tests.rs` onto the shipped `Src`.**
  - Delete the copy: `Src`, `pr`, `iff`, `cps_list`, `site`, `Dispatch`, `apply`, `cps` and the six wrapper closures.
  - Retained tests call `pr` and `iff` (`sum_loop`, `factorial`, `two_entries`, `dyn_records`, and others). Rewrite
    each such call site onto the shipped `Src::Prim` and `Src::If` (grep `pr(` and `iff(` in the file for the list).
  - `SelfCall(..)` becomes `Call(None, ..)` and `Callee(p, ..)` becomes `Call(Some(p), ..)`.
  - Hand-written `SrcFn` sources stay closures: `unary_source`, `unary_plain`, `unary_guarded` and `wrong_guard`.
- [ ] **Step 3: Rewrite `a_closure_call_with_its_head_evaluated_once_is_rejected` as a machine-side mutant.**
  - The positive half is unchanged: the head is evaluated twice on both sides, through the shipped `Apply`.
  - The mutant code lowers the head once into parameter slot 0. That slot is dead after the head's call:
    `get(0), Call(1), local.set 0, get(0), konst(32), shr_u, konst(5), get(0), wrap, CallIndirect(1)`.
  - Keep the source as shipped `Apply` (head twice).
  - Assert: `err.contains("but the source calls a function")`. The sides swap.
- [ ] **Step 4: Rewrite `prove_refuses_a_dynamic_call_against_a_static_one` as a machine-side mutant.**
  - The code makes a static `Call(0)` where the shipped `Apply` source dispatches.
  - Assert that `err` contains both "branches" and "calls", with the two halves swapped from today.
- [ ] **Step 5: Run the sim tests and the probe check.**
  - Run `cargo test -j 10 -p tatic-wasm machine::sim`.
  - `the_probe_built_statement_is_the_inline_one` must pass, with every sim test green.
- [ ] **Step 6: Gate and goldens.**
  - Run `census_gate_work`, `gate_work_by_shape` (both `-- --nocapture`) and `golden_wat` through `run.ps1 -Kind gate`,
    one command each, `-Name v012-u1-census`, `-shape`, `-gw`.
  - **Goldens:** none. Both gate-work goldens are bit-identical; any diff is a STOP (u1 is verbatim).
  - Run the sweep: `sweep.sh run u1`, then `sweep.sh diff base u1`. It must be empty.
- [ ] **Step 7: Fix the docs.**
  - `docs/proven.md`'s trust list cites `Source::cps`, which never existed. Name `crates/tatic-wasm/src/machine/source.rs`.
  - `docs/TOUR.md`: point the source-reading entry and the dynamic-call glossary entry (`Src::Apply`) to
    `machine/source.rs`.
  - Run `tour_check.sh` and `cite_check.sh`.
- [ ] **Step 8: Commit.**
  - Run `git add <this task's Files, by explicit path>`, then `git commit -m "refactor(machine): u1, the source reading moves to machine/source.rs; the sim tests use it"`.

### Task 3: The row-application builder for the existing classes

**Files:**
- Modify: `crates/tatic-wasm/src/machine/prog.rs` (add the builder; `interp`'s `bin`, `cmp`, `un` call it: they are
  locals built by the `binop` closure and by `shape`)
- Modify: `crates/tatic-wasm/src/machine/source.rs` (`cps`'s `Prim`, `If` comparator, `Apply`'s `shr_u` guard call it)
- Modify (the recorded goldens, Step 4): `crates/tatic/tests/golden/gate_work_census.txt`, `gate_work_shape.txt`
- Modify: `docs/tier-cycle/15-the-jit-and-the-target-machine/38-the-abstract-memory-under-the-work-cap-a-spike.md`
  (append the per-row build + check delta table), `docs/runs.md`

**Interfaces:**
- Produces, in `machine/prog.rs`:

  ```rust
  pub(super) fn apply_row(
      c: &mut Cx,
      class: Class,
      op: Expr,           // the row's operator, applied to the words
      dom: Option<Expr>,  // a Word row's domain circuit
      args: &[Expr],
      pick: &dyn Fn(&Cx, Expr, Expr, Expr) -> Expr,
      z: Expr,
      k: &dyn Fn(&mut Cx, Expr) -> Expr,
  ) -> Expr
  ```

  - It is the only place a row is applied to popped words. A `Word` row gives `pick(dom x y, k(op x y), z)`, written
    once.
  - A `Bit` row hands `k` the bit and a `Unary` row hands `k` `op x`.
  - It asserts `args.len() == class.pops()`.
  - Task 3 stands alone, as the spec's commit boundary fixes (the builder lands right after u1, as its own commit with
    its own golden move and sweep). Task 5 re-signs `apply_row` and rewrites these call sites on purpose.

Steps:

- [ ] **Step 1: Write `apply_row`.** Route `interp`'s `bin` and `cmp` (the guarded and unguarded `binop` closure) and
  `un` through it.
- [ ] **Step 2: Route `cps` through `apply_row`.** `Prim` gets its guard there, `If` gets its comparator's bit, and
  `Apply` gets its `shr_u` guard. Delete the inline `choose(dom ..)` constructions in `cps`.
- [ ] **Step 3: Run the targeted tests.** Run `cargo test -j 10 -p tatic-wasm machine` (direct) and the quick gate
  pass (`proof::tests::gate:: -- --skip gate_work_by_shape`, `-Name v012-builder-gate`). They must pass.
- [ ] **Step 4: Gate and goldens.**
  - Run `census_gate_work` and `gate_work_by_shape` (both `-- --nocapture`, since the cap check needs the printed
    numbers before anything is recorded) through `run.ps1 -Kind gate`, one command each (`-Name v012-builder-census`,
    `-shape`), without `UPDATE_GOLDEN`.
  - **Goldens:** the spec lets both gate-work goldens move, from term construction order, and stops only as the cap
    rule says. No `.wat` golden is expected to move: this commit changes how the source and the machine apply a row,
    not any printed text (run `golden_wat`, `-Name v012-builder-gw`, if a doubt arises). Every moved row's delta is reported (`interp`'s `bin`, `cmp` and `un` also go
    through `apply_row`, so a moved row need not hold a `Prim`, `If` or `Apply`).
  - Report each row's build + check delta, and `doubling_12`'s margin, and append the delta table to section 38.
  - STOP if `doubling_12` or any `Accepted` row reaches the cap.
  - Otherwise record with `UPDATE_GOLDEN=1` and run `sweep.sh run builder`, then `sweep.sh diff u1 builder`.
- [ ] **Step 5: Commit.** Put the per-row deltas in the message.
  - Run `git add <this task's Files, by explicit path>`, then `git commit -m "refactor(machine): one row-application builder for the machine and the source reading"`.
  - Before the commit run Global Constraints' guard loop (with `doc_index_check.sh` and `cite_check.sh`, since section
    38 changed).

### Task 4: The derived operand rule

**Files:**
- Modify: `crates/tatic-wasm/src/machine.rs:89` (delete `Class::takes_operand`), `:236` (the rule)
- Test: `crates/tatic-wasm/src/wasm.rs` (tests module)
- Modify: `docs/proven.md` (the machine bullet: an operand is admitted where the row's printed line reads it), `docs/runs.md`

**Interfaces:**
- Produces: `impl Row { pub fn reads_operand(&self, k: i64) -> bool { (self.line)(k) != (self.line)(0) } }`.
  - The operand check in `machine.rs#shape` (line :236, reached by `shape_check` and `well_formed`) refuses a row with
    `operand != 0 && !row.reads_operand(operand)`.

Steps:

- [ ] **Step 1: Write the failing test.**

  ```rust
  #[test]
  fn the_operand_rule_admits_exactly_the_four_rows_that_print_it() {
      let t = table();
      assert_eq!(t.names().len(), 17);
      let mut reads: Vec<&str> = t.names().into_iter().filter(|n| t.row(n).unwrap().reads_operand(1)).collect();
      reads.sort();
      assert_eq!(reads, ["const", "i32.const", "local.get", "local.set"]);
      // the meaning check (spec D3), at a frame width >= 2 so `local.get 1` does not assert: for every row,
      // applying its meaning with operand 1 behaves as operand 0 exactly when `reads_operand(1)` is false
      // (the 17 current rows agree with the printed-line rule); a row whose meaning ignores its operand but whose
      // line prints it, or the reverse, fails here.
  }
  ```
  - The meaning check is written in the same test, after the model of `wasm.rs#wasm_rows_are_closed_and_typed`
    (`Machine { n: 8, fw: 2, table: t }`; `(row.meaning)(&mut Cx::default(), &m, operand)`):

    ```rust
    let m = Machine { n: 8, fw: 2, table: t };
    for n in t.names() {
        let r = t.row(n).unwrap();
        let a = (r.meaning)(&mut Cx::default(), &m, 0);
        let b = (r.meaning)(&mut Cx::default(), &m, 1);
        assert_eq!(tatic_kernel::def_eq(&a, &b), !r.reads_operand(1), "{n}");
    }
    ```

    `Expr` is `Copy` but not `PartialEq`, so the comparison is `tatic_kernel::def_eq` (`reduce.rs:268`). A `Bit` or
    `Word` row's meaning ignores the operand, so `def_eq` holds and `reads_operand(1)` is false, as required; `const`,
    `i32.const`, `local.get`, `local.set` differ at operands 0 and 1 over a width-2 frame. If a row's meaning panics
    at operand 1 (a `local.get 1` needs width >= 2, which `fw: 2` gives), report it instead of working around it.

- [ ] **Step 2: Run it to verify it fails** (expect a compile error naming `reads_operand`).
  - Run `cargo test -j 10 -p tatic-wasm the_operand_rule`.
- [ ] **Step 3: Add `Row::reads_operand`, swap the rule in `shape`, and delete `Class::takes_operand`.**
  - `well_formed_rejects_unknown_rows_and_operands_on_binary_rows` keeps its `add 7` refusal through the new rule.
- [ ] **Step 4: Run the tests.** Run `cargo test -j 10 -p tatic-wasm` (direct) and the quick gate pass
  (`proof::tests::gate:: -- --skip gate_work_by_shape`, `-Name v012-operand-rule-gate`).
  - **Goldens:** none. The commit only swaps which predicate `shape_check` uses on 17 rows, and the unit test pins it
    against all 17 meanings, so there is no gate-work run and no sweep of its own (the `binders` sweep diffs against
    `builder`, Global Constraints).
- [ ] **Step 4b: Docs.** Grep `docs/` for `takes_operand` and fix each hit; add the derived rule to `docs/proven.md`'s
  machine bullet (trusted: the rule is read off the row's own line, spec Trusted base); run `cite_check.sh`.
- [ ] **Step 5: Commit.**
  - Commit procedure, then
    `git commit -m "refactor(machine): an operand is admitted where the row's line prints it; Class::takes_operand goes"`.

### Task 5: The memory binders, the two memory classes and their constructors (no rows)

**Files:**
- Modify: `crates/tatic-wasm/src/machine.rs`. `Class` gains `Mem11` and `Mem20`, with `pops` and `push` arms
  (`Mem11` pops 1 and pushes 1, `Mem20` pops 2 and pushes none). The test telescope gets `w.mem(c, x[1])`.
- Modify: `crates/tatic-wasm/src/machine/prog.rs`. `mem` reads the `Mem` mark. `MeaningEnv` gains the marks.
  `ctor_list` becomes `[Ctor; 11]`. `ctor_ty` and `interp` gain the two classes through `apply_row`.
- Modify: `crates/tatic-wasm/src/machine/statement.rs`. `head_tys` gains the five binders. `Ctxt` holds the `Mem`
  mark, `SEnv` gains `mem: MemMarks` (set where `bs` builds it), and `ret_s`, `hs`, `ts`, `bs` and `relate_fixed`
  change as in D5's table. `statement_in`'s `!quantify_fuel`
  branch changes too.
- Modify: `crates/tatic-wasm/src/machine/sim.rs`. `proof_open` uses `x[9..]` and the `x[4..9]` marks. `Sim` holds the
  `Mem` mark. `sim_step` changes for return and call, and `cont_rel_walk` binds `ks2 a mu`.
- Modify: `crates/tatic-wasm/src/machine/source.rs`. `SrcFn` takes the memory and its continuation takes
  `(value, memory)`. `Call`, `Apply` and the final `ks` take the memory.
- Modify: `crates/tatic-wasm/src/wasm.rs`. `wasm_rows_are_closed_and_typed`'s `want` match gains the closed memory
  operator type arm.
- Modify: the tests that build a memory: `machine.rs`, `machine/loop_tests.rs`, `machine/sim/tests.rs`. In the last,
  the hand-written `SrcFn` closures (`unary_source`, `unary_plain`, `unary_guarded`, `wrong_guard`, with its
  `guard_always` and `guard_vacuous` wrappers) take the memory argument and the two-argument continuation, and the
  closure in `dyn_records` that calls `cps` follows the new `cps` signature: the compile errors there are
  expected.
- Modify: `docs/TOUR.md`. The `machine.rs` entry ("an opaque memory that no row reads") and the class glossary term.
- Modify (recorded in Step 6): `crates/tatic/tests/golden/gate_work_census.txt`, `gate_work_shape.txt`.
- Modify: `docs/tier-cycle/15-the-jit-and-the-target-machine/38-the-abstract-memory-under-the-work-cap-a-spike.md`
  (append the binders commit's figures, Step 6), `docs/runs.md`.
- Modify: `docs/proven.md` (Step 6).
- Create (inline): `#[cfg(test)] mod tests` in `machine/prog.rs`, which has none today (it stays far under the 299-line
  test-placement limit).

**Interfaces:**
- Consumes: `apply_row` (Task 3).
- Produces:
  - `pub struct MemMarks { pub mem: At, pub al: At, pub nx: At, pub ld: At, pub st: At }` in `machine/prog.rs`,
    held by `MeaningEnv` (as `mem: MemMarks`) and by `statement.rs#Ctxt`.
  - `Machine::mem(&self, c: &mut Cx, mem: At) -> Expr` (today `(c, r)`).
  - `apply_row` gains `mem: Option<(&MemMarks, Expr)>`, and its `k` becomes
    `&dyn Fn(&mut Cx, Option<Expr>, Option<Expr>) -> Expr`: the pushed word if the class pushes one, and the memory if
    it is a memory class.
  - `pub type SrcFn<'a> = dyn Fn(&mut Cx, &SEnv, Expr /*mu*/, &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr + 'a`.
    The memory is an `Expr` everywhere in the source reading, as `apply_row`'s `k` already hands it: the memory after
    a `store` or `alloc` is a computed term, not a mark, and the existing `cps` convention is to pass `Expr` to `k`
    and let the receiver `c.mark` it (`gate.rs#cps_args`).
  - The post-Task-5 signatures of the source reading (so the executor settles nothing silently):
    - `SEnv` gains `pub mem: MemMarks` (the marks `Ctxt` holds), set where `bs` builds it (`statement.rs:247`);
      `cps` and `src_fn` read the marks from `e.mem`, never from a new parameter;
    - `pub fn cps(w: &Machine, e: &SEnv, c: &mut Cx, mu: Expr, s: &Src, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr`
      (the continuation gets the value and the memory, both `Expr`; a receiver that needs a mark does `c.mark`/`c.at`
      itself);
    - `pub fn src_fn<'t>(w: Machine<'t>, src: Src) -> Box<SrcFn<'t>>` is unchanged in shape: its closure forwards
      `mu` and the two-argument continuation to `cps` unchanged (same types, no conversion).
  - `apply_row`'s new shape is as above; Task 3's call sites in `interp` and `cps` are rewritten once more here, on
    purpose (Task 3 stands alone).

Steps:

- [ ] **Step 0: Write the test first, in `prog.rs`.** `machine.rs#call_constructor_types_with_sort_binders` only
  type-checks `w.prog`, so it passes at 9 and at 11 constructors and is not the red test. `ctor_list` is private to
  `prog.rs`, so the count test lives there: create `prog.rs`'s inline `mod tests` and add
  `ctor_list_has_the_eleven_constructors` (`assert_eq!(ctor_list().len(), 11)`; fails at 9).
  - Run `cargo test -j 10 -p tatic-wasm ctor_list_has_the_eleven` and see it fail before Step 2.
  - The two memory-threading mutants (a return whose memory disagrees; a call whose memory argument is dropped) need
    a row that changes the memory, so they are written in Task 11 Step 1, where the real `store` exists. No row
    changes the memory until then, and a source that returns or continues with the unchanged memory is the same term
    as the machine's: their absence here is not a gap. Task 5's threading is covered by every existing sim, machine
    and gate test staying green.
- [ ] **Step 1: Grep for every site.**
  - Run three greps, each its own site list: `grep -rn "\.mem(" crates/tatic-wasm/src`, `grep -rn "head_tys"
    crates/tatic-wasm/src` and `grep -rn "x\[4\.\.\]" crates/tatic-wasm/src`.
  - Expected `.mem(` count, from D3: 9 sites in `statement.rs`, 7 in `prog.rs`, 1 in `sim.rs#cont_rel_walk`, plus the
    tests. `head_tys` hits are its import, definition and uses (`sim.rs`, `statement.rs`); `x[4..]` is `sim.rs:128`.
    Report any difference.
- [ ] **Step 2: Add the classes and constructors.**
  - Add `Class::Mem11` and `Class::Mem20`, their constructors and their `ctor_ty`. The operator argument is
    `Pi Mem:Sort0. (Mem->V->V) -> (Mem->V->Mem) -> (Mem->V->V->V) -> (Mem->V->V->V->Mem) -> V^p -> Mem -> V^q x Mem`,
    in `Sort1`.
  - `prog.rs#ctor_list_has_the_eleven_constructors` goes green, and `machine.rs#call_constructor_types_with_sort_binders`
    stays green over the 11 constructors.
  - Run `cargo test -j 10 -p tatic-wasm ctor_list_has_the_eleven_constructors`, then
    `cargo test -j 10 -p tatic-wasm call_constructor_types_with_sort_binders` (one command each).
- [ ] **Step 3: Thread the binders and the source memory as in D5's table.**
  - Return compares the value and the memory (`sa.len() == 2`).
  - A call checks `sa[3 + mc]` against `ma[4]`, with `sa.len() == 3 + mc + 2`.
- [ ] **Step 4: Run the machine tests.**
  - Run `cargo test -j 10 -p tatic-wasm`.
  - `the_probe_built_statement_is_the_inline_one` must pass, with every machine test green.
- [ ] **Step 5: Gate, goldens and the cap stop.**
  - Run `census_gate_work`, `gate_work_by_shape` (both `-- --nocapture`), `verdicts_match` and `golden_wat` through
    `run.ps1 -Kind gate`, one command each (`-Name v012-binders-census`, `-shape`, `-verdicts`, `-gw`).
  - **Goldens:** both gate-work goldens move. No `.wat` moves.
  - Expect the verdict counts to hold (31 / 9). `census_gate_work` and `gate_work_by_shape` fail on the golden diff
    until Step 6 records it; read the printed per-row lines (`-- --nocapture`), not the pass.
  - Report `doubling_12`, the census total and every `Accepted` row's build + check against the previous goldens.
  - **STOP** if `doubling_12` crosses 2,097,152. The step runs before the commit (Step 7), so leave the work
    uncommitted, stash it by Global Constraints' STOP procedure (the numbers are quoted in the report), and give the
    user both numbers.
    The user decides between the cap and the design: the cap is anchored to `doubling(12)`, by v0.11's b1 and e1.
  - Any other `Accepted` row at or over the cap is also a STOP.
- [ ] **Step 6: Record and update the tour.**
  - Run `sweep.sh run binders`, then `sweep.sh diff builder binders`.
  - Record the goldens with `UPDATE_GOLDEN=1`, then re-run `census_gate_work` and `gate_work_by_shape` green.
  - Append to section 38 the binders commit's `doubling_12`, the census total and every `Accepted` row's build +
    check (the cap-stop evidence for the design lives in the doc, not only in a chat report), then run
    `doc_index_check.sh` and `cite_check.sh`.
  - Update `docs/TOUR.md`, then run `tour_check.sh`.
  - `docs/proven.md`: grep `opaque memory`; the machine bullet now says the memory is `Mem al nx ld st` (abstract, its
    allocator, next, load and store operators bound by the statement), still unread by any row until Task 11.
- [ ] **Step 7: Commit.**
  - Commit procedure (the goldens and section 38 are in Files), then `git commit -m "feat(machine): the abstract memory Mem al nx ld st in the statement, the walk and the source reading; Mem11 and Mem20 (no rows)"`.

### Task 6: O2, rename `Entry.arity` to `width` (mechanical)

**Files:**
- Modify: every `Entry { arity` construction and every `.arity` read on an `Entry`, under `crates/`. This leaves out
  `ir::Func.arity`, `CompiledFragment.arity` and `peel`'s arity. Staged with `git add -u crates docs/TOUR.md`
  (path-limited, so the plan file stays out) plus `docs/runs.md`.

**Interfaces:**
- Produces: `pub struct Entry { pub width: usize, pub env: EnvAccess, pub code: Vec<Ins> }`. Later tasks read
  `width`.

Steps:

- [ ] **Step 1: Rename the field.** Let the compiler list the sites; the spec estimates about 70.
  - `Ins::Call`'s doc becomes "pops the callee's width".
- [ ] **Step 2: Build and test.** Run `cargo build -j 10 -p tatic-wasm -p tatic --tests` and
  `cargo test -j 10 -p tatic-wasm`. This renames the five `.arity` reads on `Entry` in
  `proof/tests/modules.rs` (:191, :192, :264, :265, :369) too.
  - **Goldens:** none. Gate-work and `.wat` are unchanged.
- [ ] **Step 3: Update the tour and commit.**
  - Update `docs/TOUR.md`'s `Entry / EnvAccess` glossary term ("its arity" becomes "its width"), then run
    `tour_check.sh`.
  - Run `git add -u crates docs/TOUR.md docs/runs.md`, then `git commit -m "refactor(machine): Entry.arity is Entry.width (O2)"`.

### Task 7: Step 1, env words as leading slots (f1, x1, y3) and the open direct call

**Files:**
- Modify `crates/tatic-wasm/src/machine.rs`:
  - `EnvAccess` becomes `Direct | Pointer`;
  - delete the `shape_check` refusals at :197-212 (`Params(k >= 1)` and y1);
  - `shape`: `CallIndirect(w)` pops w + 1;
  - update the `CallIndirect`, `dynamic_set`, `EnvAccess` and `shape_check` docs.
- Modify `crates/tatic-wasm/src/machine/prog.rs`: `seq_step`'s `CallIndirect` types w + 1, and `unpack_indirect` splits
  off the index and runs `unpack` at w.
- Modify `crates/tatic-wasm/src/machine/source.rs`: `Apply` passes the env half `wrap(shr_u(head, 32))` (guarded) as
  the first argument to `call_dyn`.
- Modify `crates/tatic-wasm/src/print.rs:18`: delete the `$e{i}` loop. Every slot prints `$p{i}`, env words first,
  and slot 0 of a `Pointer` record prints `i32`.
- Modify `crates/tatic/src/proof/gate.rs`:
  - add `closure_width`;
  - add `width_check`, run in `build` before the `source_fn` loop;
  - `pairing` loses its `peel` arity check;
  - `Reading` gains `width`, `env`, `base` and `records`;
  - add `read_var`;
  - `CombinatorCall` takes a `Direct` callee with captures and refuses a `Pointer` callee;
  - `nested`, `call_arities` and `closure_call_arities` go through `closure_width`: `nested`'s clause compares
    `closure_call_arities(..).last()` (now a width) against `closure_width(MAX_NEST)`, not `MAX_NEST`, and its
    `Pointer` test is `r.width == closure_width(1)`. A literal `k <= MAX_NEST` would lower the bound from three
    arguments to two.
- Modify `crates/tatic/src/jit/lower_wat.rs`:
  - `FnCx` gains `env_len: usize` (the env-word count for a direct record, 1 for a `Pointer` one); its existing
    field `env: EnvAccess` stays (`read` and the `SelfCall` arm use it), so the count must not reuse that name;
  - `function` sets `width` and `rev_slots(width)`;
  - `SelfCall` pushes the env words as rows;
  - `read` reads env words at slot k, or as a load through slot 0 (still `Raw` until Task 11), and reads
    `Read::Param(li)` at slot env + li;
  - the env reads (`local.get $env` at :433 and :562, `local.get $e{k}` at :436 and :560) become
    `Ins::Row { name: "local.get", operand }` rows (spec D1: operand k in a `Direct` record, 0 for `$env`), in `read`
    and the `SelfCall` arm. At this task a `local.get` row prints `$p{i}` (`ops.rs:58`), so `$env` becomes `$p0` and
    `$e{k}` becomes `$p{k}` in the goldens, as spec D7 says; headers stay named until Task 9. A literal numeric
    `Raw` `local.get 0` is not allowed here: it would print differently from Step 8's prediction and fire a false
    STOP. The few `Raw` lines that remain (the loads through slot 0, until Task 11) put the slot read in a row
    first, followed by the `Raw` `i64.load`;
  - add `closure_width` and use it in both emits;
  - the scaffold declares `$ty{w}` by width.
- Modify the docs that name `$p{li}`/`$e{k}` (D1's grep): `crates/tatic/src/jit/ir.rs:65` (`Read`) and its `twice`
  fixture comment, and `crates/tatic/src/verify/decompile.rs:66`. Also the `ty1`/`tyK`/`$ty{` docs:
  `lower_wat.rs`'s module doc and scaffold comment, `templates.rs`'s stage-chain doc, and `print.rs`'s
  `call_indirect` test doc.
- Create: `crates/tatic/src/proof/tests/capturing.rs` (registered in `crates/tatic/src/proof/tests.rs`).
- Test files:
  - `crates/tatic/src/proof/tests/gate.rs` (also: `gate_big` and `uncompiled` become `pub(super)`, which
    `capturing.rs` needs; `forced_fast` stays private);
  - `crates/tatic/src/proof/tests/gate_mutants.rs` (:449, :460);
  - `crates/tatic/src/proof/tests/loop_form.rs` and `toy_table.rs` (a `Params(0)` site each; `toy_table.rs` also holds
    a `CallIndirect`);
  - `crates/tatic/src/jit/tail_rule_tests.rs` (2 `Params(` sites);
  - `crates/tatic-wasm/src/machine/loop_tests.rs` (1 `Params(0)` site);
  - `crates/tatic-wasm/src/machine/sim/tests.rs`;
  - `crates/tatic-wasm/src/print.rs` (tests);
  - `crates/tatic/src/jit/lower_wat.rs` (tests :685, :739);
  - `crates/tatic/src/jit/compile/tests.rs` (:278, :303, :358, :551, :812, :813, :817);
  - `crates/tatic/src/jit/tests.rs:499`;
  - `crates/tatic/src/testing/ins_mutate.rs`;
  - the 16 `Params(0)` sites in tests (D1's list). Stage by the grep, not by memory:
    `grep -rln "Params(\|CallIndirect" crates/` lists every file this task touches, and each is in Files (checked at
    plan time: `proof/tests.rs` holds neither).
- Modify `PARKED.md` and the chapter-15 section `36-what-blocks-the-last-notcovered-rows.md`.
- Modify (Step 8): `crates/tatic/src/proof/tests/baseline.rs` (`VERDICTS`, `BASELINE`), the 16 `.wat` goldens and
  both gate-work goldens under `crates/tatic/tests/golden/`.
- Modify (Step 10): `docs/TOUR.md`, `docs/proven.md`, `docs/runs.md`, any curated `docs/runs/2026-11-15/` rows.

**Interfaces:**
- Consumes: `Entry.width` (Task 6) and the memory-threading `SrcFn` (Task 5).
- Produces:
  - `pub enum EnvAccess { Direct, Pointer }`
  - `fn closure_width(args: usize) -> usize`, once in `proof/gate.rs` and once in `jit/lower_wat.rs` (args + 1 on
    each side; the two never share code)
  - `fn width_check(store: &TermStore, frag: &CompiledFragment) -> Result<(), String>`. For each position holding both
    a source and a record, the width must equal a + |`free_vars`| (`Direct`) or a + 1 (`Pointer`).
  - `fn read_var(rd: &Reading, v: usize) -> Option<Src>`
    - v < a gives `Param(width - 1 - v)`;
    - v ≥ base gives capture j = the rank of v − base in `free_vars`, which is `Param(j)` in a `Direct` record;
    - a `Pointer` record's capture is refused until Task 11;
    - the self binder is refused.
  - `fn source_fn<'s>(table, store, h, rec: &Entry, records: &'s [Option<&'s Entry>], pos_of, fast, nest) -> Option<(usize, Box<SrcFn<'s>>)>`
  - `ins_mutate::arg_ranges`: `CallIndirect(w) => w + 1`.

Steps:

- [ ] **Step 1: Write the failing tests in `proof/tests/capturing.rs`.**
  - `a_direct_record_reads_its_capture`: a `Direct` record of width 2 that reads its capture is `Accepted`. This
    replaces `gate.rs#a_record_with_an_env_parameter_is_rejected_by_the_shape_check`, which moves here renamed.
  - `factorial_in_the_pointer_layout_is_accepted`, in `capturing.rs` (the spec's Checks put it at the gate). Build it
    as `gate.rs#a_record_with_an_env_parameter_is_rejected_by_the_shape_check` builds its fixture: `compiled(&factorial)`
    and `with_entry` to the hand-moved code:
    - `Pointer`, env word in slot 0, width 2 (`a + 1`, no captures), parameter reads at 1;
    - the non-tail self call pushes `local.get 0` first.

    Assert `gate(..) == Verdict::Accepted`: it is the gate-level cover of D4's rule that a self call passes slots
    `0 .. width - a` on a `Pointer` record at step 1. If `parse` refuses it, record the measured verdict and message
    as a finding and pin that, never weakening the assert silently.
  - Its machine-layer twin, in `crates/tatic-wasm/src/machine/sim/tests.rs` (`on_module`, `Rec` and `rec` are private
    there): the same code with a hand-built `Src`; `shape_check` + `prove` + `holds` are `Ok`.
  - No new test for the three-argument bound: the existing three-argument `nested(&s, &frag)` assertion
    (`gate.rs`, the test beside `a_unary_closure_call_past_max_nest_is_not_covered`) already passes at base and is the
    guard for the `closure_width(MAX_NEST)` bound (a literal `k <= MAX_NEST` would break it). It stays green here, and
    the four-argument test stays `NotCovered` until Task 10.
  - `a_direct_width_that_disagrees_with_its_captures_is_rejected_by_pairing`. Take `oversized`'s fragment with
    `$c0`'s width set to 3. The verdict is `Rejected(Layer::Pairing, why)`, with `why` naming the position and the
    width, before `parse`.
  - `a_width_zero_pointer_record_fails_the_width_check` (Review Focus 1). Set factorial's entry to `Pointer`, width 0.
    The verdict is `Rejected(Layer::Pairing, _)`.
  - `a_capture_gap_reads_by_free_vars_rank` (Review Focus 2). `\p q r. (\x. x + p + r) 1` compiles, its callee is
    `Direct` with width 3, and the gate says `Accepted`. Swapping the two leading arguments at the call
    (`args_swapped` on ranges 0 and 1) is `Rejected`. The term holds a literal beta-redex, which
    `compile_specialised` (what `compiled()` in `proof/tests/gate.rs` uses) beta-v-reduces away, leaving no closure;
    so this test, and `nested_head_slots_do_not_collide` (Task 10, same reason), build the fragment with
    `try_compile` on the unspecialised term, as `env_word_loops_run_and_match_eval` does, then call `gate` on it.
  - `a_capturing_direct_loop_is_accepted` (Review Focus 3).
    - The term is `\k n. (rec g m acc = if m <= 0 then acc else g (m - 1) (acc + k)) n 0`.
    - `gate(table(), &s, h, &frag) == Verdict::Accepted`, asserted directly (as `a_pointer_record_calling_its_own_arity_pairs`
      does through `gate_big`). `prove_install` returns a bool and sends `NotCovered` to `kernel_verify`, so a `true`
      from it would not show the verdict.
    - Through `JitEngine::apply` it runs like `eval` at k ∈ {-3, 0, 7} and n ∈ {0, 5, 100000}.
    - The spec calls this loop "coverable from step 1" but it is not a census row, so the `Accepted` pin is a
      measurement. If the verdict is not `Accepted` after Step 5, report the verdict and its message as a finding
      (no stop), and keep the test as an expected-verdict pin of what was measured; never weaken the assertion
      silently.
- [ ] **Step 2: Rewrite the existing tests (Checks, step 1).**
  - `a_direct_call_into_a_pointer_record_is_refused`: written directly in `capturing.rs` (it is born there, so Task
    12 only flips and renames it); the old `gate.rs` test (`:530`) is deleted in this step.
    - Fixture: `compiled(&tc::let_bound_factorial_10)` (`test_corpus`; its entry calls the closed combinator `$c0`
      directly, the term `modules.rs#call_site_mutants_are_rejected` edits as `flip_row(.., 0, ..)`), with record 0
      moved by hand to the `Pointer` layout (flag, width a + 1, parameter reads at +1). The caller pushes
      `i64.const 0` and `wrap` before the arguments. Read the layout from a printed record, not from memory.
    - Assert `Verdict::NotCovered(_)` from `parse`.
    - Also assert that factorial's self call with a bare `Pointer` flag flip is now `Rejected(Layer::Pairing, _)`.
  - `a_pointer_record_passes_the_shape_check`: `get(1)` and `width: 2`.
  - `a_pointer_record_calling_its_own_arity_pairs`, `a_closure_call_at_another_arity_is_not_covered` and
    `a_unary_closure_call_past_max_nest_is_not_covered`: assert width 2 where they assert arity 1. Each
    `CallIndirect(k)` operand in `gate.rs` goes to k + 1, as do `gate_mutants.rs:449` and `:460`.
  - `machine/sim/tests.rs`:
    - `dyn_records`, `a_dynamic_cycle_is_found` and `prove_refuses_a_dynamic_cycle` read `get(1)` and take their
      width fields;
    - their `CallIndirect` operands go up by 1;
    - `apply_code(k)` emits `CallIndirect(k + 1)` behind a pushed env half, and the env half now ends
      `shr_u; wrap` (the shipped `Apply` passes `wrap(shr_u(head, 32))`; `lower_wat.rs:470-472` (the `konst(32)`, `shr_u`, `wrap` pushes in `CallUnknown`) already emits it).
      The same `row("wrap")` goes after `row("shr_u")` in `a_closure_call_with_its_head_evaluated_*` and in Task 2's
      machine-side mutant code, or the walk compares the source's `wrap(env)` with an unwrapped word. That mutant's
      `CallIndirect(1)` operand also becomes 2 (the callee width), or it fails shape or pairing for the wrong reason;
    - `a_closure_call_wider_than_every_record_answers_z` keeps its `answers_z(.., 2, 0) == (true, true)` at the new
      operand (it already exists; spec deviation 2).
  - New in `machine/sim/tests.rs`: `call_dyn_finds_a_pointer_record_with_its_env_word`. A `Pointer` record of width 2
    (env word, one parameter) is reached by an `Apply` at one argument. `prove` is `Ok` and `holds` against the
    statement.
  - `print.rs#call_prints_by_the_tail_rule`: the entry becomes `Direct` with width 3, and the pinned header
    `(param $p0 i64) (param $p1 i64) (param $p2 i64)`. `call_indirect_prints_its_arity_type` is unchanged in output.
    Its doc reads the operand as the width.
  - `lower_wat.rs#a_directly_called_capturing_combinator_takes_its_captures_as_parameters`: replace the text assert
    with `records[0].env == EnvAccess::Direct && records[0].width == 2`. `env_word_loops_run_and_match_eval`'s `want`
    becomes `EnvAccess::Direct`, and its "These terms are `NotCovered`" sentence is reworded: the direct loop is
    covered from this step and the `Pointer` loop from step 3.
  - `jit/compile/tests.rs`:
    - the `$ty1` asserts at :278, :303, :358 and :551 become `$ty2`, and :551's `!contains("$ty2")` becomes
      `!contains("$ty3")`;
    - :813 becomes `(type $ty2 (func (param i32) (param i64) (result i64)))`;
    - `call_indirects(.., 1)` at :812 and :817 becomes `call_indirects(.., 2)`;
    - :840-841 (`arg_ranges(&block[..at], a + 2, ..)` and `assert_eq!(ranges.len(), a + 2)`): `a` is now the callee
      width, so the head, the env half and `a - 1` arguments make `a + 1` operands; both `a + 2` become `a + 1`
      (recheck against the measured range count, which is the one fact to read off the first run).
  - `gate_mutants.rs:421-452` (`closure_convention_mutants_are_rejected_on_the_carrying_recursion`) hard-codes
    positions: its `pack`, the `splice_at` positions and the `get(1)`/`get(2)` operands. Re-read each against the
    new code of `$c0`/`$c1` (every parameter read moves +1 in a `Pointer` record, and the `CallIndirect` operand
    goes up by 1), and re-derive the positions from a printed entry; assert on the new `pack` text, never on a
    guessed offset.
  - `jit/tests.rs:499`: `$ty2` becomes `$ty3`.
  - The 16 `Params(0)` test sites become `Direct`.
  - `Params(1)` at `lower_wat.rs:757` and `print.rs:152` is handled as above.
- [ ] **Step 3: Write the mutants (Checks, step 1) in `gate_mutants.rs`.**
  - `step1_capture_mutants_are_rejected`, on `oversized`'s fragment and on factorial's `Pointer` layout. Each is
    expected `Rejected` (`check_frag`), never `NotCovered`:
    - the env word in the wrong slot (`Rejected(Walk)`);
    - a `Direct` capture read one slot off (`Rejected(Walk)`);
    - a `CallIndirect` operand one short (`Rejected(Shape)` or `Rejected(Pairing)`, as measured; record which).
  - Name each measured layer in the test.
- [ ] **Step 4: Run the new tests to verify they fail.**
  - Run `proof::tests::capturing` (`-Name v012-step1-red`).
  - Expected: a compile error naming `EnvAccess::Direct` (red, by Global Constraints).
- [ ] **Step 5: Implement in D1's site order (Files above).**
  - The commit ends with `grep -rn "Params(" crates/` empty.
  - The `ty1`/`tyK`/`$ty{` grep finds no doc that reads the family by closure arity.
  - `read_var` replaces `parse`'s `Var` rule and also reads `VarCall`'s head.
  - A self call passes slots `0 .. width - a` first.
- [ ] **Step 6: Run the targeted tests.**
  - Run `cargo test -j 10 -p tatic-wasm` directly. Run `proof::tests` (`-Name v012-step1-tests`; the bare substring
    also runs `gate_work_by_shape`, `doubling_12` at about 1.58 M work, and all of `gate_mutants`; the quick pass is
    `proof::tests -- --skip gate_work_by_shape`), `jit::` and the `testing::ir_fuzz` tests, one wrapped run each.
  - Expected red until Steps 7 and 8 (the `VERDICTS` flip and the golden recording): `verdicts_match` (it sees
    `oversized` Accepted while `VERDICTS` says `NotCovered`), `census_gate_work`, `gate_work_by_shape`,
    `golden_wat`, and `baseline_fixture_matches` only if `oversized`'s `installs` flips (Step 8 re-measures its
    `BASELINE` line). Every other failure is real. The same rows by name are not a Global Constraints STOP: that rule
    covers a `VERDICTS` row outside the targets changing kind.
  - `proof/tests/modules.rs#call_site_mutants_are_rejected` and `#case_13_controls_are_rejected` still expect
    `Layer::Shape` with no edit: this is the early width check's guard. The five `Entry` width reads in
    `modules.rs` (renamed in Task 6) are reviewed and unchanged.
- [ ] **Step 7: Measure `oversized` first.**
  - `census_gate_work` skips every row whose `VERDICTS` entry is not `Accepted` (`baseline.rs`), so first flip
    `oversized_source_with_a_shrinking_step` to `Accepted` in `VERDICTS` (Step 8's edit, made now), or the row prints
    no line and the stop cannot fire. Until the goldens are recorded `census_gate_work` fails on the golden diff;
    read the printed `oversized` line, not the pass.
  - Run `census_gate_work` (`-Name v012-step1-oversized`) and, as its own command, `proof::tests::gate::gate_work_by_shape`
    (`-Name v012-step1-shape`), both with `-- --nocapture`. The first prints the `oversized` row; only the second
    prints `doubling_12` (Global Constraints, Commands).
  - **STOP** if its build + check is ≥ 2,097,152. Report the number; the milestone would read 33 / 7. The user
    decides. Leave the work uncommitted, stashed by Global Constraints' STOP procedure (new untracked files added by
    path first, so the stash holds them).
  - **STOP** too if either run shows `doubling_12` or any other `Accepted` row at or over 2,097,152 (the spec's
    per-step stop; `doubling_12` is not a `VERDICTS` row). Read it from `gate_work_by_shape`'s printed
    `gate_work doubling_12` line, since the goldens are still red here.
- [ ] **Step 8: Goldens, `VERDICTS` and `BASELINE`.**
  - **Goldens:** 16 `.wat` goldens, the union of two grep sets (checked at plan time; re-run both):
    - `grep -l '\$ty' crates/tatic/tests/golden/*.wat` (14 files): `$ty{a}` becomes `$ty{a+1}` (every `$ty1` is `$ty2`,
      the type body is unchanged). Eight of them change in nothing else: `branching_non_tail_closure_carrying_recursion`,
      `closure_typed_loop_carried_parameter_loop`, `inconsistent_arity_loop_carried_parameter_loop`, `iterate`,
      `non_tail_closure_carrying_recursion`, `tail_recursive_loop_with_if_between_closures_self_call_arg`, `twice`
      and `twice_inc_5`;
    - `grep -lE 'param \$e[0-9]|local.get \$e(nv|[0-9])' crates/tatic/tests/golden/*.wat` (8 files): `$e{k}` to
      `$p{k}`, `$env` to `$p0`, `$p{j}` to `$p{j+env}`. Six of them also hold `$ty` (`a_pap_capturing`,
      `a_pap_non_capturing`, `over_application_if_between_closures`, `over_application_pap_producing_root`,
      `partial_application_loop`, `tail_recursive_loop_with_pap_producing_root_self_call_arg`); two do not
      (`a_capturing_closure_call`, `capturing_closure_loop`).

    The perl prediction applies both rules. The gate-work goldens move too, and the census gains `oversized`.
  - The rule applies to record functions only. The discriminator for the script: a function whose body opens with
    the four `(local ...)` lines is a record; one without them is an `emit_pap_wrapper` function and is skipped (both
    share the header shape `(param $env i32) (param $p0 i64)`). Five of the files (`a_pap_capturing`, `a_pap_non_capturing`,
    `over_application_pap_producing_root`, `partial_application_loop`,
    `tail_recursive_loop_with_pap_producing_root_self_call_arg`) also hold `emit_pap_wrapper` text
    (`(param $env i32) (param $p{i} i64)`, `local.get $env`); the wrapper keeps its old text until Task 8.
  - The substitutions cannot run one after another (`$e0` to `$p0` collides with the old `$p0`). Predict the new
    text with one single-pass `perl` script, written to a file in the scratchpad (not python, not stdin), that takes
    each record function's env count and rewrites `$e{k}`, `$env` and `$p{j}` in one `s///ge` with a lookup; run it
    over `git show HEAD:<golden>` and diff against the recorded result.
  - Diff each `.wat` against that prediction before recording it with `UPDATE_GOLDEN=1` (it writes in place; the
    prediction is compared with `git diff`, and the tree is restored with `git checkout -- crates/tatic/tests/golden`
    if it does not match).
  - Any other golden is a STOP.
  - Read the recorded gate-work diff per row (build + check) and `doubling_12`'s margin against
    `gate_work_shape.txt`: **STOP** if `doubling_12` or any `Accepted` row is at or over 2,097,152.
  - `VERDICTS`: `oversized_source_with_a_shrinking_step` becomes `Accepted`, giving 32 / 8.
  - `BASELINE`: re-measure `oversized`'s row with
    `print_baseline_rows -- --ignored --nocapture` (`-Name v012-step1-baseline`; wrapped, since it drives every
    census term through `JitEngine::apply`; it is `#[test] #[ignore]` and prints with `println!`) and set it to what it measures. No flip is
    assumed. `HELD_OUT` is unchanged.
- [ ] **Step 9: Sweep and count.**
  - Run `sweep.sh run step1` and `sweep.sh diff binders step1`.
  - List every `NotCovered` → `Accepted` move outside `VERDICTS`, every `Rejected(Shape)` → `NotCovered` move, and
    every install flip (D1's table).
  - Any `Accepted` → other move, or any new `Rejected`, is a STOP.
  - The count probe's patch is layout-independent (Task 0 Step 2), so it applies unchanged; if it does not
    compile, fix the patch only in ways that leave its asserts and the measured terms the same, and re-measure `base`
    with the fixed patch (checkout of the base commit in a scratch worktree) so the delta stays comparable.
  - Run `loop-icount.sh step1`. Report the per-iteration delta against base for the direct term. If base printed
    `interpreted` there is no delta, and the step1 count is the reference for Task 10. A rise is reported, not a stop
    (the spec requires the A/B at steps 1 and 2 only).
  - List each `NotCovered` row whose message moved (the `Params`/`$e` lines go), with before and after.
- [ ] **Step 10: Fix the docs.**
  - Grep `crates/` for `NotCovered`, "not covered" and "Raw or heap line" in tests and comments. Fix each claim this
    step falsifies.
  - `36-what-blocks-the-last-notcovered-rows.md`: put `oversized`'s build + check into the j1 paragraph. Its blocker
    and mechanism tables lose `oversized`'s row and the first mechanism's row.
  - `PARKED.md`:
    - delete "Dead env pushes before a loop-form `br`";
    - shrink "Direct calls into `Pointer` records" to `parse`'s refusal, with step 4 (Task 12) as its trigger;
    - reword "Closures of more than one arity in one module" from arity to width (one width among `Pointer` records
      and closure calls; a unary module's calls at width 2), and recheck its evidence test names.
  - `docs/TOUR.md`: the `Entry / EnvAccess` term (`Direct | Pointer`, width) and the dynamic call (width-keyed).
  - `docs/proven.md` (grep `arity` in the pairing and header bullets, ~:373-393): the pairing check is the width check
    (`a + |free_vars|` for `Direct`, `a + 1` for `Pointer`); the `Pointer` flag and `CallIndirect`'s width operand are
    trusted inputs (spec Trusted base); the statement's new shape (the frame has the width, and is zero past the
    parameters); the `local.get`/`local.set` bound still says width until Task 10.
  - Run `tour_check.sh` and `cite_check.sh`.
- [ ] **Step 11: Commit.**
  - Commit procedure (Files includes `baseline.rs`, the goldens, `docs/TOUR.md` and `docs/proven.md`); then `git commit -m "feat(gate): env words are leading frame slots (f1, x1, y3); oversized is Accepted"`.

### Task 8: t1 wrapper commit

**Files:**
- Modify: `crates/tatic/src/jit/lower_wat/templates.rs:71` (`emit_pap_wrapper`) and its doc.
- Modify (Step 2): the five wrapper `.wat` goldens under `crates/tatic/tests/golden/`, `docs/runs.md`.

**Interfaces:**
- Consumes: Task 7's printed form.
- Produces: the wrapper prints numeric locals with an unnamed header, `$env` as 0 and `$p{i}` as i + 1.

Steps:

- [ ] **Step 1: Restyle `emit_pap_wrapper`** and update the wrapper doc.
- [ ] **Step 2: Golden check.**
  - Run `golden_wat` and `cargo test -j 10 -p tatic jit::`.
  - **Goldens:** five `.wat` files, each in its wrapper only: `a_pap_capturing`, `a_pap_non_capturing`,
    `over_application_pap_producing_root`, `partial_application_loop` and
    `tail_recursive_loop_with_pap_producing_root_self_call_arg`.
  - Review the five diffs (wrapper only), then record them with `UPDATE_GOLDEN=1` and re-run `golden_wat` green.
  - No gate-work golden moves (both bit-identical): run `census_gate_work` (`proof/tests/baseline.rs`) and
    `gate_work_by_shape` (`proof/tests/gate.rs`) through `run.ps1 -Kind gate`, one command each (`-Name
    v012-t1-wrapper-census`, `-shape`); a moved line is a STOP.
  - Run `sweep.sh run t1-wrapper` and `sweep.sh diff step1 t1-wrapper`; it must be empty.
- [ ] **Step 3: Commit.**
  - Run Global Constraints' guard loop, then `git add <this task's Files, by explicit path>`, then `git commit -m "refactor(jit): the partial-application wrapper prints numeric locals (t1)"`.

### Task 9: t1 printer commit

**Files:**
- Modify: `crates/tatic-wasm/src/print.rs` (`print_func`: `(param i64)` per slot, `(param i32)` for slot 0 of
  `Pointer`; `print_body` operands numeric)
- Modify: `crates/tatic-wasm/src/ops.rs` (`local_get_row`, `local_set_row`: `local.get {k}`, and their docs)
- Modify: `docs/proven.md` (the header and its bound rationale: the `$p{i}` format claims; Task 10 changes the bound again)
- Modify (Step 3): the 29 non-`REJECTED` `.wat` goldens under `crates/tatic/tests/golden/`, `docs/runs.md`.

**Interfaces:**
- Produces: printed `local.get i` / `local.set i` and unnamed headers.

Steps:

- [ ] **Step 1: Update the printer tests first.**
  - `print.rs#print_body_shapes` and `call_prints_by_the_tail_rule` pin `local.get 0` and `(param i64) (param i64)
    (param i64)`.
  - Run `cargo test -j 10 -p tatic-wasm print`. Expected: FAIL.
- [ ] **Step 2: Implement.**
  - The rows' `line` prints the bare index.
  - `print_func` keeps one type branch on `EnvAccess` for slot 0.
- [ ] **Step 3: Verify the goldens.**
  - Run `golden_wat` with `UPDATE_GOLDEN=1`. It writes in place (there is no scratch directory), so the check is
    `git diff`: for each golden, `git show HEAD:<path>` piped through this literal program must equal the working
    copy. If any differs, restore with `git checkout -- crates/tatic/tests/golden` and STOP:

    ```bash
    sed -E 's/local\.(get|set) \$p([0-9]+)/local.\1 \2/g; s/\(param \$p[0-9]+ (i32|i64)\)/(param \1)/g'
    ```

    (The spec's `\d` and unescaped parentheses are shorthand; this is the form that runs under `sed -E`. Not python.)
  - **Goldens:** all 29 non-`REJECTED` `.wat` files, exactly as the regex predicts. The five `rejects_*` files and
    both gate-work goldens do not move. Anything else is a STOP.
  - Run `census_gate_work` and `gate_work_by_shape` through `run.ps1 -Kind gate`, one command each (`-Name
    v012-t1-printer-census`, `-shape`); both goldens must not move.
  - Run `sweep.sh run t1-printer` and `sweep.sh diff t1-wrapper t1-printer`; it must be empty.
- [ ] **Step 4: Docs and commit.**
  - Update the `ops.rs` docs and `docs/proven.md`, then run `cite_check.sh`.
  - Run Global Constraints' guard loop, then `git add <this task's Files, by explicit path>`, then `git commit -m "refactor(print): numeric printed locals with unnamed headers (t1)"`.

### Task 10: Step 2, scratch slots, the head once and v1 (D2, D6)

**Files:**
- Modify `crates/tatic-wasm/src/machine.rs`:
  - add `Entry::locals()`;
  - `shape_check`'s `gets` bound becomes width + the body's instruction count at any depth (`visit_ins`).
- Modify `crates/tatic-wasm/src/machine/statement.rs`: `widen` takes the max of `locals()` and each `CallIndirect`
  operand.
- Modify `crates/tatic-wasm/src/machine/sim.rs`:
  - `CallRule` gains `pad: usize`;
  - `proof_open` nests the pad telescope;
  - delete the padding-zero check at :365-368.

  Under the fallback: the check stays and `loop_form` zeroes the slots instead.
- Modify `crates/tatic-wasm/src/machine/source.rs`: `Apply` evaluates the head once, in D6's order.
- Modify `crates/tatic-wasm/src/print.rs`: the header declares `(local i64)` for each slot in `width .. locals()`,
  and the four unconditional locals go.
- Modify `crates/tatic/src/jit/lower_wat.rs`:
  - `FnCx` gains the allocator;
  - `CallUnknown` lowers its head once through a slot;
  - `push_closure_env` (`$envtmp`), `pap_env` (`$papenv`) and `dynamic_apply` (`local.tee`, `$envtmp`) use slots;
  - `emit_wrapping_div` takes `&FnCx` and its five slot accesses become rows;
  - `pack` and `pap_env` lose `extend`, an empty env is `i64.const 0`, and a direct call into a `Pointer` callee adds
    `wrap`; `pap_env`'s per-slot stores (and `push_closure_env`'s) take their address as `local.get S; wrap` once
    `$envtmp` becomes an i64 slot, or the module fails wasm validation;
  - `extend` once after `call $alloc`;
  - delete the module doc's cap mentions and the `CallUnknown` twice comment.
- Modify `crates/tatic/src/jit/ir.rs` (delete `MAX_NEST` at :123 and its `Dispatch` doc mention at :36).
- Modify `crates/tatic/src/jit/compile.rs` (delete `widest_call` at :291 and its clause in `build`).
- Modify `crates/tatic/src/proof/gate.rs` (delete the `MAX_NEST` import, `nested`'s clause and its doc).
- Modify `crates/tatic/src/testing/ins_mutate.rs` (`arg_ranges` takes whole arguments; add a tests module).
- Modify `crates/tatic/src/jit/tail_rule_tests.rs` (take `print_func`'s header).
- Tests:
  - `crates/tatic/src/proof/tests/{modules,loop_form,gate,capturing,gate_mutants,baseline}.rs`;
  - `crates/tatic-wasm/src/machine/sim/tests.rs`;
  - `crates/tatic/src/jit/compile/tests.rs`;
  - `crates/tatic-wasm/src/print.rs`.
- Modify: `PARKED.md`, the chapter-15 section `35-unary-closure-calls-nested.md`, `docs/TOUR.md` and `docs/proven.md`.
- Modify (Step 6): the 29 non-`REJECTED` `.wat` goldens and both gate-work goldens under
  `crates/tatic/tests/golden/`; `crates/tatic/src/proof/tests/baseline.rs` if `BASELINE` moves; `docs/runs.md`.

**Interfaces:**
- Consumes: Task 1's v1 outcome; Task 7's `EnvAccess`, `closure_width` and `FnCx.env_len`.
- Produces:
  - `impl Entry { pub fn locals(&self) -> usize }`: the max of the width and 1 + the largest slot any `local.get`
    or `local.set` row names, at any depth.
  - `FnCx { .., next: std::cell::Cell<usize> }` with `fn take(&self) -> i64` and `fn release(&self, s: i64)`.
    `release` asserts that `s` is the last slot taken (stack discipline).
  - `fn pad(e: &Entry, own: bool) -> usize` in `sim.rs`: `locals() - width` if `own` and the code holds a `Br` (at
    any depth, via `visit_ins`), else 0. Both `CallRule` construction sites in `proof_open` call it: the callee rules
    (built from `cs`) with `own = false`, and the entry's own restart rule (`own`, built inside the induction step)
    with `own = true`. This is the observable seam the O3 test reads; `CallRule` itself is never reachable from a
    test.
  - `CallRule { head, g, bm, bs, law, pad: usize }`. Never read "entry" here as the module entry (`entry_pos`) or as
    the struct `Entry`; the rules are per record:
    - a record's own restart rule (the one a `Br` in its own body uses) has pad = `pad(e, true)`, whatever its
      position;
    - the rule any other record's call to it sees has pad 0 (`pad(e, false)`).
    - The rule applies the law to `slots[mc..mc + pad]` after the arguments: the pad binders are at zeros at an
      entry or a callee call, and take the current frame's scratch slots only at a `Br` restart. One rule with a
      parameter, not a branch (D2).
  - `arg_ranges(before, arity, arities, table)`, same signature, same partition for every argument that is a plain
    expression (`ins_mutate.rs:55-75` today). The algorithm is the whole-argument scan of the spec's D2 (the
    paragraph "Sites beyond the above ... `arg_ranges`"), with net-stack accounting (`local.set` and `store` push
    none): a zero-push row just before an argument's start joins the argument that follows it, with the chunk that
    feeds it. The spec also records the counterexample (`a; b; add; c`) that the earlier wording split wrongly.

Steps:

- [ ] **Step 1: Write the failing tests.**
  - `machine/sim/tests.rs#call_rule_pads_only_records_holding_a_br` (O3): calls `pad` directly on three hand-built
    entries. A loopless record with a head slot (`locals() > width`, no `Br`) gives 0; a looping record with a
    scratch slot gives `locals() - width`; a looping record built as a non-entry position's record gives the same.
    The gate-work goldens hold only build + check numbers, so they cannot show pads.
  - `ins_mutate.rs` (new inline `mod tests`): `arg_ranges_takes_a_closure_call_argument_whole`. Take a `Call` whose
    second argument is a D6 closure call: `node; local.set S; local.get S; i64.const 32; i64.shr_u; i32.wrap_i64;
    arg; local.get S; i32.wrap_i64; call_indirect 2`. `arg_ranges` returns that whole sequence as one range,
    `local.set` included.
  - `proof/tests/modules.rs#a_padding_slot_read_is_rejected` expects `Layer::Walk` (machine `0 + 1` against source
    `x + 1`).
  - New beside it: `a_local_get_past_width_plus_code_is_rejected_by_shape`. A `local.get` whose operand is the width
    plus the body's instruction count is `Rejected(Layer::Shape, _)`.
  - `modules.rs#a_callee_loop_form_is_accepted_and_its_mutants_rejected`: "callee: Set 2 past the arity" expects
    `Layer::Walk`, and its `local.set 2` message assert goes.
  - `loop_form.rs`: mutants (d) (`loop_form(c, o, &[2, 0])`) and (d3) (`loop_form(c, o, &[1])` on `tail_pap`) expect
    `Layer::Walk`. The count stays `assert_eq!(ms.len(), 54, ..)`.
  - `gate.rs#a_unary_closure_call_past_max_nest_is_not_covered` inverts and is renamed
    `a_unary_four_argument_closure_call_nests`.
    - Assert `nested(&s, &frag)` and `Verdict::Accepted`.
    - Measure it. If its work crosses the cap, it pins `NotCovered(over the work budget ..)` instead, and
      `MAX_NEST` still goes.
  - Fixtures that shift at this task (update them by re-reading a printed record, not by guessing offsets):
    - `jit/compile/tests.rs#closure_lines_are_rows` (~:793) expects entry rows `("i32.const", 0)` and `("extend", 0)`:
      `pack` and `pap_env` lose `extend` and an empty env is `i64.const 0`, so it asserts the new rows (`extend`
      once after `call $alloc`, which this fixture's entry does not reach: drop `extend` from its list and read the
      closure word as the new head-slot sequence);
    - `gate_mutants.rs#a_twice_with_one_closure_call_is_rejected` positions `9..12` (and the `get(0), wrap,
      CallIndirect(1)` sequence): the head now goes through a slot (`local.set S; local.get S; ..`), so re-derive
      the inner call's range and its operand from a printed `twice` entry;
    - `gate_mutants.rs#closure_convention_mutants_are_rejected_on_the_carrying_recursion`: its `pack` loses
      `extend` here (Task 7 already moved its positions).
  - `jit/compile/tests.rs`: replace `a_closure_call_past_max_nest_stays_flat` (:875) with
    `a_generic_unary_module_nests_a_four_argument_call_and_stays_fast`. The module has `needs_generic_dispatch` and a
    four-argument call. It nests, and `m.dispatch == Dispatch::Fast`.
  - `machine/sim/tests.rs`:
    - `a_closure_call_with_its_head_evaluated_once_is_rejected` inverts and is renamed
      `a_closure_call_with_its_head_evaluated_twice_is_rejected`;
    - the once-lowered code (on scratch slot 1; its `CallIndirect` operand is the callee width, as in Task 7)
      against the shipped once-reading `Apply` holds;
    - Task 2's machine-side mutant flips: the head is lowered twice against a source that reads it once, asserting
      `err.contains("the machine calls a function but the source")`.
  - `capturing.rs`: `nested_head_slots_do_not_collide` (Review Focus 4).
    - The term is `\x. (\f g. f (g 1 2) 3) (\a b. a + b) (\a b. a - b)`.
    - The entry's two `local.set` operands differ.
    - The gate says `Accepted`, and `JitEngine::apply` equals `eval` at x ∈ {0, 5}.
  - `baseline.rs#every_function_header_declares_the_scratch_locals`: rename it
    `every_function_header_declares_exactly_its_scratch_locals`. The header has exactly `locals() - width`
    `(local i64)` lines.
  - `print.rs#call_prints_by_the_tail_rule` loses the four locals.
  - Same file, `arg_ranges_keeps_a_multi_instruction_plain_argument_split`: `Call` of arity 2 whose first
    argument is `a; b; add` and whose second is `c` splits as `0..3`, `3..4` (the existing partition; `args_swapped`
    and the other `edit_call_site` consumers depend on it). This one is a guard, expected green at base and after
    (the current backward scan already gives that split); it is not part of "see it fail".
  - Run each of the others to see it fail; run the guard to see it pass.
- [ ] **Step 2: Write the mutants (Checks, step 2) in `gate_mutants.rs`.**
  - `step2_scratch_mutants_are_rejected`.
  - Under v1: a scratch slot read before its write in a loop on
    `tail_recursive_loop_with_if_between_closures_self_call_arg` is `Rejected(Walk)`. Under the fallback, test a loop
    form that skips the zeroing instead.
  - The head lowered twice against a source read once.
  - A scratch slot that collides with a parameter.
  - Each one `Rejected`, its layer named as measured.
- [ ] **Step 3: Implement.**
  - The allocator and every scratch user, `locals()`, the header, the `gets` bound and `widen`.
  - The head once on both sides, by D6's rules:
    - a `Read` head goes through the slot too (one rule; the `Read` special case is removed);
    - the slot is taken before the arguments and released after the last `local.get` of it, so an argument's own
      lowering takes other slots;
    - the emitted order is the head lowered into the slot, the env half `local.get S; i64.const 32; i64.shr_u;
      i32.wrap_i64`, the arguments, then `local.get S; i32.wrap_i64` and `call_indirect`;
    - the source's `Apply` reads in the same order: head as a mark, env half, arguments, then `wrap(head)`.
  - `dynamic_apply` keeps the raw closure word in its slot and wraps it at the read (`local.get S; i32.wrap_i64`),
    as `$papenv` does today (`local.tee $papenv`, then `wrap` for the index): the spec's D2 fallback zeroing depends
    on the slot holding the raw word.
  - The `MAX_NEST` deletions.
  - v1 (`pad`, `proof_open`, the deletion of the padding-zero check), or D2's fallback as Task 1 recorded. Under the
    fallback, the padding-zero check stays, and a `PARKED.md` entry for v1, with its trigger, lands in this commit.
- [ ] **Step 4: Run the targeted tests.**
  - Run each of `cargo test -j 10 -p tatic proof::tests`, `cargo test -j 10 -p tatic jit::` and
    `cargo test -j 10 -p tatic testing::` through `run.ps1 -Kind gate -Name v012-step2-tests-<n>` (one command each),
    and `cargo test -j 10 -p tatic-wasm` by Global Constraints' wrapper rule.
  - Run the `testing::ir_fuzz` differential tests.
  - Expected red until Step 6 records the goldens: `golden_wat`, `census_gate_work`, `gate_work_by_shape`, and
    `baseline.rs` tests that read them. `every_function_header_declares_exactly_its_scratch_locals` is red from
    Step 1 and passes after Step 3.
    Every other failure is real.
- [ ] **Step 5: The six loops.**
  - Run `census_gate_work` and `gate_work_by_shape`, each with `-- --nocapture` and its own `-Name`
    (`v012-step2-cap-census`, `v012-step2-cap-shape`).
  - `census_gate_work` must keep `iterate`, `closure_typed_loop_carried_parameter_loop`,
    `inconsistent_arity_loop_carried_parameter_loop`, `tail_recursive_loop_with_if_between_closures_self_call_arg`,
    `inconsistent_arity_iterate` and `iterate_creating_a_closure_over_g` `Accepted`.
  - **STOP** if one goes over the cap or is refused by the kernel under v1. Report the row, its number or message,
    and bring D2's fallback to the user. It is not taken silently. Leave the work uncommitted, stashed by Global
    Constraints' STOP procedure.
- [ ] **Step 6: Goldens.**
  - **Goldens:** all 29 non-`REJECTED` `.wat` files (the four locals go; the head slot; `extend` after
    `call $alloc`), and both gate-work goldens.
  - Under O3, an unpadded record moves by its head slot and wider frame only, and a padded one also by its pads;
    `call_rule_pads_only_records_holding_a_br` (Step 1) is the check, not the goldens.
  - Content check (the file names alone prove nothing). Slot numbers and the `(local i64)` count come from the
    allocator, which the old text does not carry, so the script predicts neither. One perl script in the scratchpad
    (not python), over `git show HEAD:<golden>` for each of the 29, drops the four unconditional `(local ..)` header
    lines and rewrites the empty-env closure value `i32.const 0` + `i64.extend_i32_u` (followed by `i64.const 32;
    i64.shl`) to `i64.const 0`, and does nothing else. Twelve goldens hold `i64.extend_i32_u`
    (`grep -l i64.extend_i32_u`; `twice_inc_5` is one of them, with only that closed value to change). The header's `(local i64)` lines are compared against `Entry::locals()` read from the
    built record (`every_function_header_declares_exactly_its_scratch_locals` already checks them). Classify each
    record by content, not by whether it has a closure call:
    - (a) No allocation, division or closure call: it equals the old text after the script's two rewrites (empty
      diff). A record that only builds a closed or empty-env closure value belongs here, since the rewrite covers it.
    - (b) It allocates, tees or divides (a closure or pap env, or `emit_wrapping_div`): reviewed against a stated
      shape with the slot number free. `call $alloc; i64.extend_i32_u; local.set S`, each store as `local.get S;
      i32.wrap_i64; <value>; i64.store offset=8j`, the value as `local.get S`, and no `$envtmp`, `$papenv`, `$diva`
      or `$divb` left. A second perl normalises `local.(get|set) S` and the wrap/extend pairs, then diffs. The
      expected list is the six goldens `a_pap_capturing`, `a_pap_non_capturing`,
      `over_application_if_between_closures`, `over_application_pap_producing_root`, `partial_application_loop` and
      `tail_recursive_loop_with_pap_producing_root_self_call_arg`; review each by eye.
    - (c) A closure call may also differ by D6's head sequence (`local.set S; local.get S; ..`, the env half,
      `local.get S; i32.wrap_i64`); list those records and review each diff by eye.
    - A difference outside these classes is a STOP.
  - Report per row, with `doubling_12`'s margin against `gate_work_shape.txt`. `doubling_12` or any `Accepted` row at
    or over the cap is a STOP.
- [ ] **Step 7: Sweep and count.**
  - Run `sweep.sh run step2` and `sweep.sh diff t1-printer step2`.
  - List the terms whose code or install changes through the nesting, and every `Dispatch` move from `Curried` to
    `Fast` (the sweep's `dispatch` column, Task 0), with before and after. Those are the named moves; any other move
    follows Global Constraints' sweep rule (a `NotCovered -> Accepted` move outside `VERDICTS` is listed, not a STOP).
  - List each `NotCovered` row whose message moved (the scratch `Raw` lines go), with before and after.
  - Run `loop-icount.sh step2` and report the per-iteration delta against `step1` for the direct term (no delta if
    step1 printed `interpreted`).
- [ ] **Step 8: Fix the docs.**
  - Grep `MAX_NEST`, "MAX_NEST is 3" and the nest-doubling wording across `docs/tier-cycle/` (index
    `docs/tier-cycle/README.md`), `docs/TOUR.md` and `PARKED.md`. Fix or annotate every hit, including
    `35-unary-closure-calls-nested.md`'s "The cap" bullet.
  - `PARKED.md`: delete "Nested closure calls double per argument" and "Scratch locals (`local.set` past the
    parameters)".
  - `docs/TOUR.md`: add `locals()`, the scratch slots and the head once.
  - `docs/proven.md`: the `local.get`/`local.set` bound is the width plus the body's instruction count, and the header
    declares `(local i64)` for `width .. locals()` (grep `bounds a`, `scratch locals`).
  - Run `tour_check.sh` and `cite_check.sh`.
- [ ] **Step 9: Commit.** If `lower_wat.rs` or `prog.rs` would pass 1000 lines, follow Global Constraints (a mechanical
  in-file split inline; a boundary-moving split goes to the user first).
  - Commit procedure, then `git commit -m "feat(jit): scratch slots past the width, the head lowered once, v1 pads; MAX_NEST goes"`.

### Task 11: Step 3, the memory rows, `Record` and `Op` (O1 row handles)

**Files:**
- Modify: `crates/tatic-wasm/src/ops.rs` (row builders for `alloc`, `load`, `store`) and `crates/tatic-wasm/src/wasm.rs#table`
  (the rows, `Dom::TOTAL`)
- Modify: `crates/tatic-wasm/src/machine.rs`. `Row` gets a manual `Debug` that prints `name`.
- Modify `crates/tatic-wasm/src/machine/source.rs`:
  - `Src<'t>` has `Op` and `If(cond, then, else)`, and gains `Record`;
  - add `CELL_BYTES`;
  - the fallible constructors;
  - `cps` has one `Op` arm, through `apply_row`.
- Modify `crates/tatic/src/proof/gate.rs`:
  - `parse` builds `Op`, `If` and `Record`;
  - `read_var` reads a `Pointer` capture as `Op(load, 8j, [Param 0])`;
  - a closure value is `Op(or, [Op(shl, [Record caps, Lit 32]), Lit pos])`;
  - delete `source_fn`'s row-name list.
- Modify `crates/tatic/src/jit/lower_wat.rs`. `push_closure_env`, the `$env` loads, `i32.const` and `alloc` become
  rows, and the last `raw(` outside `emit_wrapping_div` goes.
- Create: `scripts/check/raw_check.sh`, `scripts/check/raw_check_check.sh`
- Modify (Step 7): the gate-work census golden under `crates/tatic/tests/golden/`, `crates/tatic/src/proof/tests/baseline.rs`
  (`VERDICTS`; `BASELINE` only for a row other than the two `over_application` ones, whose lines must not move),
  `docs/runs.md`.
- Tests:
  - `crates/tatic-wasm/src/wasm.rs`;
  - `crates/tatic/src/jit/op_table_tests.rs`;
  - `crates/tatic/src/proof/tests/{gate,capturing,gate_mutants,baseline}.rs`;
  - `crates/tatic/src/testing/ins_mutate.rs`;
  - `crates/tatic-wasm/src/machine/sim/tests.rs`: the hand-built sources go through `Src::op`, `Src::cond` and
    `Src::apply` with `.unwrap()`, because the constructors are fallible and take `&Table`. (`loop_tests.rs` builds
    no `Src` or `SrcFn`: `grep -n "Src\|SrcFn" crates/tatic-wasm/src/machine/loop_tests.rs` finds nothing, so it is
    not listed.)
- Modify `CLAUDE.md` (one line for the new guard, beside the other `scripts/check` lines), `PARKED.md`, the
  chapter-15 sections 36 and 37, `docs/TOUR.md` and `docs/proven.md`.

**Interfaces:**
- Consumes: `MemMarks` and the memory-aware `apply_row` (Task 5), and `Entry::locals` (Task 10).
- Produces, in `machine/source.rs`:
  - `pub const CELL_BYTES: u128 = 8;`
  - the `Src<'t>` enum:

    ```rust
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

    (`Record` holds its row handles, as `Apply` holds `shr_u` and `wrap`: O1 removes the by-name lookups and their
    `.expect`s, so `cps` reads the handles from the variant, never from the table by name. It holds no `i32.const`
    handle: the spec makes the size a source `Lit`, because the machine's `i32.const` row hands its continuation the
    reduced literal (`ops.rs#i32_const_row`), so both sides apply `al` to `lit(n, CELL_BYTES * caps.len())`; `cps`
    builds that term as it builds `Src::Lit`, with no row lookup and no extra failure case.)
  - `impl<'t> Src<'t> { pub fn op(t: &'t Table, name: &str, operand: i64, args: Vec<Src<'t>>) -> Option<Self> }`:
    `None` when the row is missing or `args.len() != row.class.pops()`.
  - `pub fn cond(t: &'t Table, cmp: &str, a: Src<'t>, b: Src<'t>, then: Src<'t>, els: Src<'t>) -> Option<Self>`:
    requires a `Bit` row.
  - `pub fn apply(t: &'t Table, head: Src<'t>, args: Vec<Src<'t>>, nest: bool) -> Option<Self>`.
  - `pub fn record(t: &'t Table, caps: Vec<Src<'t>>) -> Option<Self>`: looks up `alloc`, `extend`, `wrap` and `store`
    once and keeps the handles in `Record`; `None` if one is missing.

Steps:

- [ ] **Step 1: Write the failing tests.**
  - `wasm.rs#wasm_rows_are_closed_and_typed`: its name list gains `alloc`, `load` and `store`, and its cases type
    them.
  - `the_operand_rule_admits_exactly_the_four_rows_that_print_it` becomes
    `the_operand_rule_admits_exactly_the_rows_that_print_it`, with
    the sorted list `["const", "i32.const", "load", "local.get", "local.set", "store"]` of 20 rows. `alloc` is
    refused.
  - `jit/op_table_tests.rs`: `memory_rows_agree_with_wasmtime_on_alloc`, on the real `$alloc`:
    - `alloc` answers the pointer and bumps it by the size;
    - `store` then `load` at the same address and offset answers the word;
    - stores at offsets 0 and 8 of one record do not interfere.
  - `capturing.rs`:
    - `a_capturing_closure_value_is_accepted`: `\x g. g (\y. x + y)`, an entry that allocates, gated `Accepted`.
    - `record_and_push_closure_env_store_captures_in_one_order`. A `Pointer` record makes a closure of two of its own
      captures; the second capture's load reads the memory after the first store. It is gated `Accepted`, and a
      mutant with the stores swapped is `Rejected(Walk)`.
    - `a_capturing_pointer_loop_is_accepted` (Review Focus 5): the second term of
      `lower_wat.rs#env_word_loops_run_and_match_eval`, gated `Accepted`. If it is not, report its verdict and
      message as a finding, not a stop: it is not a census row.
  - `gate.rs#what_cps_cannot_take_is_not_covered` loses its `"a capturing closure"` case. The non-tail `If` cases stay.
  - `baseline.rs`:
    - `verdicts_match`'s message becomes `"{name}: a Raw line is NotCovered (Goal 5)"`.
    - New: `the_capturing_if_row_is_refused_at_its_non_tail_if`. Two terms, each built with `uncompiled` (Task 7 makes
      it `pub(super)`) from source text, with no surgery on a built term:
      `\x. (\g. g 5) ((\x. if 0 < x then (\y. x + y) else (\y. x - y)) x)` (`calls_a_capturing_closure_picked_by_if`'s
      text) has `source_fn` `None` at the refused position, and
      `\x. (\g. g 5) ((\x. (\y. x + y)) x)` (the `then` arm only) has `source_fn` `Some` there. If the second term
      compiles to a different record layout, pin and report what was measured; never weaken the first assert.
  - `machine/sim/tests.rs`, the two memory-threading mutants (moved here from Task 5, where no row changes the
    memory), built with `on_module` over the shipped table and hand-written `SrcFn` closures:
    - `a_return_whose_memory_disagrees_is_rejected`: machine code that `store`s and returns a word, against a
      source that returns the memory unchanged. `prove` is `Err`;
    - `a_call_whose_memory_argument_is_dropped_is_rejected`: a callee that `store`s, called by a source that
      continues with the pre-call memory instead of the one the call returns. `prove` is `Err`.
  - `ins_mutate.rs`: `arg_ranges_takes_a_record_argument_whole`. An argument holding a `Record` (`local.set` and the
    `store`s) is one range.
- [ ] **Step 2: Write the mutants (Checks, step 3).**
  - `gate_mutants.rs#step3_memory_mutants_are_rejected`, on `over_application_if_between_closures`. Each is
    `Rejected`, never `NotCovered`, its layer named as measured:
    - a wrong store offset;
    - a dropped store;
    - a store of another capture's value;
    - a wrong load offset;
    - an `alloc` size too small;
    - the pack's shift changed;
    - an `alloc` with an operand, which is `Rejected(Shape)` by the derived rule.
  - The row filter in `every_row_has_an_operator_swap_mutant` keeps only `Word` and `Bit` rows, as it does today.
- [ ] **Step 3: Write the guard.**
  - `scripts/check/raw_check.sh [file]` fails on a `raw(` call in `file` (default
    `crates/tatic/src/jit/lower_wat.rs`) outside the body of `emit_wrapping_div`. It has no allowlist. The pattern
    matches calls only, never the definition `fn raw(` (`lower_wat.rs:615`); the definition line is excluded, or `raw`
    is deleted in this task if no call remains, in which case `raw_check_check.sh` covers a fixture that still
    defines it.
  - `raw_check_check.sh` passes a temp file as the argument: one with a call inside that function (must pass), one
    with a call outside (must fail), and one with only a `fn raw(` definition (must pass).
  - Run `bash scripts/check/raw_check_check.sh`. Expected: PASS once the guard is written.
  - Also run `bash scripts/check/raw_check.sh` on the real file before Step 4: it must FAIL there (the calls still
    exist), which is this task's red.
- [ ] **Step 3b: Run the Step 1 and Step 2 tests to see them fail.** Run `cargo test -j 10 -p tatic-wasm wasm_rows`
  (direct), then `capturing` and `memory_rows_agree` (`-p tatic`, wrapped, one command each). Expected: FAIL (no `alloc`, `load` or
  `store` row yet).
- [ ] **Step 4: Implement.**
  - Add the rows (D3's table, the operand in bytes).
  - Write the source changes (D4).
  - Make the lowering's rows: the `i32.const` size, then `alloc`, `extend` and `local.set S`, then for each capture
    j: `local.get S`, `wrap`, the capture, `store` with operand `j * WORD_BYTES` (the lowering's constant; the source
    reading's `CELL_BYTES` supplies its own, and the walk compares them, spec D3). The value is `local.get S`. `pap_env` (its size
    `i32.const`, `call $alloc` and per-slot `i64.store offset=slot*WORD_BYTES` raw calls) becomes the same
    `i32.const`, `alloc` and `store` rows, with `local.get S; wrap` as each store's address; the PAP goldens must
    not move.
  - Add the guard.
  - Add `Row`'s `Debug`.
- [ ] **Step 5: Run the targeted tests.**
  - Run `cargo test -j 10 -p tatic-wasm` directly, and each of `cargo test -j 10 -p tatic proof::tests`,
    `... jit::` and `... testing::` through `run.ps1 -Kind gate -Name v012-step3-tests-<n> -Affinity CFF`.
  - Run `bash scripts/check/raw_check.sh`.
  - Expected red until Step 7 (the `VERDICTS` flip and the census golden): `verdicts_match`, `census_gate_work`,
    and `baseline.rs` tests that read them; every other failure is real, and not a Global Constraints STOP.
- [ ] **Step 6: The two target rows and their stops.**
  - `census_gate_work` and `verdicts_match` read `VERDICTS`, which still says `NotCovered` for the two
    `over_application` rows (`baseline.rs:321`, `:339`), so first flip both to `Accepted` (Step 7's edit, made now).
    Without it `census_gate_work` prints no line for them and the cap stop cannot fire. Read the printed lines
    from `census_gate_work` and, as its own command, `gate_work_by_shape` (`-Name v012-step3-cap-census`, `-shape`,
    both `-- --nocapture`; `doubling_12` prints only in the second); the golden diff is expected until Step 7 records it.
  - Re-run `a_unary_four_argument_closure_call_nests` (Task 10) with the memory rows and report its build + check
    (spec D6: measured at step 2 and again at step 3). If it now crosses 2,097,152, pin it
    `NotCovered(over the work budget ..)` instead.
  - **STOP** if either `over_application` row measures ≥ 2,097,152. Report the number.
  - **STOP** if `doubling_12` or any other `Accepted` row (including the rows that already were) measures
    ≥ 2,097,152 in the same run (the spec's per-step stop). Report the number and `doubling_12`'s margin.
  - **STOP** if a comparison is not syntactic: the walk or the kernel refuses the row on a `ld`/`st` term mismatch
    that is not a lowering bug. Bring the user hypotheses over `al`, `nx`, `ld`, `st` that wasm satisfies (e.g.
    `ld (nx m n) = ld m`) as statement binders, not a concrete heap.
  - **STOP** if either `over_application` row's `BASELINE` line moves (`installs`, `compiled`, `specialised`; `baseline_fixture_matches` does not compare `tree` for a non-held-out row, so a `tree` move is only reported).
- [ ] **Step 7: Goldens and `VERDICTS`.**
  - **Goldens:** no `.wat` file moves. The six goldens that allocate are where a difference would show:
    `a_pap_capturing`, `a_pap_non_capturing`, `over_application_if_between_closures`,
    `over_application_pap_producing_root`, `partial_application_loop` and
    `tail_recursive_loop_with_pap_producing_root_self_call_arg`.
  - In the gate-work goldens, only the census gains the two `over_application` rows.
  - Any other golden is a STOP. Read the recorded gate-work diff per row (build + check) and `doubling_12`'s margin
    against `gate_work_shape.txt`: any `Accepted` row at or over 2,097,152 is a STOP.
  - `VERDICTS` reads 34 / 6 / 0: both `over_application` rows are `Accepted`.
  - List each `NotCovered` row whose message moved.
- [ ] **Step 8: Sweep.**
  - Run `sweep.sh run step3` and `sweep.sh diff step2 step3`. List every move (the two `over_application` rows are
    the named ones; Global Constraints' sweep rule decides the rest).
  - Run the `testing::ir_fuzz` differential tests.
- [ ] **Step 9: Fix the docs.**
  - Grep `crates/` for `NotCovered`, "not covered" and "Raw or heap line". Fix each falsified claim, including
    `env_word_loops_run_and_match_eval`'s doc for the `Pointer` loop.
  - Section 36: its blocker and mechanism tables lose the two `over_application` rows.
  - Section 37: add a line pointing to the rows' measured work.
  - `PARKED.md`:
    - delete "The heap relation on the frame (after v0.8)";
    - add "Allocator bounds and the 32-bit allocation pointer" (what / why parked / trigger "a row that allocates
      near the memory limit, or an allocator change" / evidence the Trusted base / status parked).
  - `docs/TOUR.md`: the memory rows, `Record`, `Op`, and `machine/source.rs`'s `Src`.
  - `CLAUDE.md`: one line for `raw_check.sh`, in the form of the other guard lines.
  - `docs/proven.md` (machine bullet): the three row meanings (`alloc`, `load`, `store` over `Mem al nx ld st`), the
    wasm instance argument for the layout (cell size `CELL_BYTES` = 8, captures in `free_vars` order), that the
    allocator bounds stay in the trusted base, that `load`'s meaning returns the memory so its type no longer confines
    it to reading (w1's con), and that a record's `EnvAccess` is read from untrusted records but only picks the layout
    the reading predicts, which the walk checks, so a wrong value is `Rejected` or `NotCovered`, never `Accepted`
    (spec Trusted base).
  - `ROADMAP.md`'s v0.12 Done-when is now met. Say so in the report; the tag is the user's.
  - Run `tour_check.sh`, `cite_check.sh` and `layout_check.sh`.
- [ ] **Step 10: Commit.**
  - Commit procedure (the guard loop plus `raw_check`), then `git commit -m "feat(gate): alloc, load and store rows over the abstract memory; Record and Op in the source reading; both over_application rows Accepted"`.

### Task 12: Step 4, y2, direct calls into `Pointer` records

**Files:**
- Modify: `crates/tatic/src/proof/gate.rs` (`parse`'s `CombinatorCall` arm reads a `Pointer` callee)
- Tests: `crates/tatic/src/proof/tests/capturing.rs`, `crates/tatic/src/proof/tests/gate_mutants.rs`
- Modify: `PARKED.md`; `docs/TOUR.md` if its `CombinatorCall` note changes

**Interfaces:**
- Consumes: `Src::op`, `Src::record` (Task 11).
- Produces: a `Pointer` callee reads as `Call(Some(pos), [Op(wrap, [Record(caps)])] ++ args)`.

Steps:

- [ ] **Step 1: Write the failing tests.**
  - Flip Task 7's fixture `a_direct_call_into_a_pointer_record_is_refused` (already in `capturing.rs`) and rename it
    `a_direct_call_into_a_pointer_record_is_accepted`. It expects `Verdict::Accepted`: its caller pushes `wrap(Record [])`.
  - `a_capturing_combinator_called_directly_and_as_a_value_is_accepted`. Source (through `uncompiled`):
    `\k n. let w = rec g m acc = if m <= 0 then acc else g (m - 1) (acc + k) in w n 0 + (rec f i h = if i <= 0 then h n 0 else f (i - 1) h) 1 w`
    (`env_word_loops_run_and_match_eval`'s two terms joined through one `let`). Assert the record behind `w` is
    `EnvAccess::Pointer`, that the entry's WAT has a `call $c{w}` and a `call_indirect`, and `Verdict::Accepted`. If
    the lowering gives `Direct` or inlines `w`, build the record by hand as Task 7's
    `a_direct_call_into_a_pointer_record_is_refused` does (`with_entry`), and report the measured layout; never assert a
    layout that was not measured.
  - `gate_mutants.rs#step4_dropped_env_word_is_rejected`: drop the callee's env word from that direct call. It is
    `Rejected`, its layer named as measured.
- [ ] **Step 1b: Run them to see them fail.** Run `capturing` (`-Name v012-step4-red`) and, as its own
  command, `step4_dropped` (`-Name v012-step4-red-mutant`), both wrapped. Expected: the first two fail with `NotCovered` (the refusal), the mutant
  test fails because the refusal is a `NotCovered`, not a `Rejected`.
- [ ] **Step 2: Implement.** Delete `parse`'s `Pointer`-callee refusal. The branch on env kind reads the callee
  record's `EnvAccess`.
- [ ] **Step 3: Run the tests and the sweep.**
  - Run `cargo test -j 10 -p tatic proof::tests` through `run.ps1 -Kind gate -Name v012-step4-tests -Affinity CFF`
    (the bare filter also runs `gate_work_by_shape` and all of `gate_mutants`); the quick pass is
    `... proof::tests -- --skip gate_work_by_shape`.
  - **Goldens:** none. It changes the reading only, so the gate-work goldens are bit-identical.
  - `VERDICTS` is unchanged at 34 / 6 / 0.
  - Run `sweep.sh run step4` and `sweep.sh diff step3 step4`. Expected diff: none (inference). List each `NotCovered -> Accepted` move outside `VERDICTS`; the
    others follow Global Constraints' sweep rule.
  - List each `NotCovered` row whose message moved (the `Pointer`-callee refusal goes), with before and after.
- [ ] **Step 4: Fix the docs.**
  - Grep `crates/` for stale `NotCovered` claims.
  - `PARKED.md`: delete "Direct calls into `Pointer` records".
  - Run `cite_check.sh`.
- [ ] **Step 5: Commit.**
  - Run `tour_check.sh` if `docs/TOUR.md` changed.
  - Commit procedure, then `git commit -m "feat(gate): y2, a direct call into a Pointer record reads its env word as a leading argument"`.
- [ ] **Step 6: Close the spec and the plan.**
  - Move every leftover to `PARKED.md` first (each with its why and trigger).
  - Set `status: done` in the spec and this plan (the plan's Task 1 Step 6 amendments go in with it), run
    `front_matter_check.sh`, then `git add` the two files by explicit path and
    `git commit -m "docs: the v0.12 spec and plan are done"`.

## End-state fit

The spec's "End-state fit" table (15 rows, including the `raw(` guard) is the authority and applies unchanged; this
plan only fixes which task lands each row, and a reviewer checks that every spec row has a task:

- one source reader (u1): Task 2; one row-application builder: Tasks 3 and 5; the derived operand rule: Task 4
  (it replaces `Class::takes_operand`);
- the abstract memory and the source memory (s1): Task 5; the rows `alloc`, `load`, `store`, `Record`, `Op`, the
  capture reading and the `raw(` guard: Task 11; allocator bounds (PARKED): Task 11;
- width, `Direct | Pointer`, `CallIndirect` keyed by width (f1, y3, x1): Tasks 6 and 7 (the rename is Task 6);
- numeric printed locals (t1): Tasks 8 and 9;
- scratch slots, one allocator, head once (e1, i1), `MAX_NEST` and its deletions, v1 pads, and the empty env and
  record value as an `i64` slot: Task 10;
- y2, direct calls into `Pointer` records: Task 12.

Plan-only additions: the builder lands before the operand rule and the binders (Tasks 3 to 5), and the operand rule
precedes the memory classes, so `reads_operand` is the rule the new rows meet.

Dated tooling (Task 0) lives in `docs/runs/2026-11-15/`, which is the record, not product code. The spike's code is
not merged. Its patch is the record, and section 38 holds its findings.

## Spec deviations

1. **The third `Params(1)` test site.** The spec (D1, its `Params(` list) attributes it to
   `lower_wat.rs#a_directly_called_capturing_combinator_takes_its_captures_as_parameters`. The literal is at
   `crates/tatic/src/jit/lower_wat.rs:757`, in `env_word_loops_run_and_match_eval`. The named test (:685) holds
   none; it asserts the header text `(func $c0 (param $e0 i64) (param $p0 i64)` at :692. Task 7 changes both.
2. **`a_closure_call_wider_than_every_record_answers_z` already exists**
   (`crates/tatic-wasm/src/machine/sim/tests.rs:560`). Checks lists "a closure call wider than every record" as new
   in step 1. Task 7 updates the existing test to the width operand instead of adding one.
3. **`testing/ins_mutate.rs` has no tests module** (153 lines, no `#[cfg(test)]`). Its new tests (Tasks 10 and 11) need
   an inline `mod tests`.
4. **The test-only `Params(0)` count is right, but `machine.rs` holds two more** (:173, :200: a doc and the refusal's
   message). Task 7 deletes them with the refusal. `lower_wat.rs:241` is the production entry. Neither is in D1's
   16.
5. **`factorial_in_the_pointer_layout_is_accepted` is built in `capturing.rs`, not `proof/tests/gate.rs`** (the
   spec's Checks name `gate.rs`; it is at its size limit, Global Constraints). `with_entry` hands the gate a
   hand-moved record, so it asserts `gate(..) == Accepted`. A machine-layer twin in `machine/sim/tests.rs` is added.
6. **The O3 pad check is a unit test on `sim.rs#pad`, not a gate-work diff** (the goldens hold only build + check
   numbers): Task 10 Step 1's `call_rule_pads_only_records_holding_a_br`. `CallRule` is never reachable from a test
   (the rules are locals of `proof_open`'s closures), so Task 10 extracts `pad(e, own)` as the seam.
7. **The step-1 golden split is 8 + 8, not the spec's "14 + 2".** Measured: `grep -l '\$ty'` finds 14 goldens and
   `grep -lE 'param \$e[0-9]|local.get \$e(nv|[0-9])'` finds 8, six of them in both, so the union is 16 (8 that
   change in `$ty{a}` alone, 8 that renumber `$e{k}`/`$env`/`$p{j}`). The 16 is the spec's own total; only the
   split differs (Task 7 Step 8).
8. **The two memory-threading mutants are in Task 11, not step 0.** No row changes the memory until `store`, so a
   return or call that drops it is not distinguishable from the correct term earlier (Task 5 Step 0); the spec's
   step-0 Checks do not list them.

## Calls this plan made

- Names the spec leaves open:
  - `apply_row`, `MemMarks`, `Row::reads_operand`, `closure_width` (once per side), `width_check`, `read_var`;
  - `Src::op` / `cond` / `apply` / `record`, `CELL_BYTES`;
  - `CallRule.pad`, `FnCx::take` / `release`;
  - the test names in Tasks 4, 7, 10, 11 and 12;
  - the new section file 38's slug.
- Interface calls the spec leaves to the builder: `SEnv` gains `mem: MemMarks` (set where `bs` builds it; `cps` and
  `src_fn` read the marks from `e`, never from a new parameter); `SrcFn` takes the memory `mu: Expr` and its
  continuation takes `(value, memory)`, both `Expr`, because a memory after a `store` or `alloc` is a computed term,
  not a mark (Task 5 Interfaces).
- `Ctor` needs no new variant: `Ctor::Leaf(Class)` covers `Mem11` and `Mem20`.
- The allocator uses `Cell<usize>`, because `node` takes `&FnCx`.
- The sweep keys a term by its test thread name and its `Hash` Debug form. Task 0's A/A shows whether that is stable.
- The loop count is a two-size difference, which cancels compile and gate work. ICOUNT's runner passes no
  environment, so the two sizes are two ignored tests.
- `Record` carries no `i32.const` handle: the size is a source `Lit` (spec D4), see Task 11's Interfaces.
- A Task 7 stop at `oversized` leaves the work stashed, not committed. The spec says only "stop". The stash keeps the
  user's choice open, between the cap and 33 / 7.

## Review log

Self-review, one pass:
- Coverage: each Checks bullet maps to a task, D1 to D7 each map to tasks, and every spec stop maps to a STOP step:
  - Task 1 steps 4 and 6;
  - Task 5 step 5;
  - Task 7 step 7;
  - Task 10 step 5;
  - Task 11 step 6, including `BASELINE`;
  - the unlisted-golden and verdict stops in Global Constraints and each Goldens line.
- Names are consistent from Task 6 on (`width`, `EnvAccess::Direct`, `apply_row`).

Not grounded in code, because they do not exist yet or were not read line by line:
- the exact sites of the step-0 `.mem(` grep (Task 5 step 1 is the authority);
- whether a `CallIndirect` operand one short is refused by the shape check or by the pairing (Task 7 records it);
- the layers of the step-3 mutants beyond `alloc`-with-operand.

Rounds 5 and 6 (42 findings, 13 material; all applied, two proportion findings skipped in round 6): the Trusted base
had no `docs/proven.md` task; the Pointer-layout factorial test had left the gate; two positional cargo filters; the
fold-Task-3 decision; Task 10's golden check keyed on "has a closure call" (now classes by content) and predicted
slot numbers it cannot know; every `NotCovered -> Accepted` move was a STOP against the spec; spike worktree rows
lost on removal; plain `git worktree remove` refusing a dirty tree; the STOP stash took the spec and plan edits.

Round 7 (19 findings: 7 material, 12 minor; 17 applied, the proportion one in part; 2 skipped: one already stated, one wrong): the material
ones were (1) Task 7 Step 8's golden prediction named only the `$e` files and said `iterate` and `twice` alone change
only `$ty` (it is eight files; both grep sets are now listed); (2) Task 10 Step 6's class (a) forgot the
empty-env closure value change `i32.const 0; i64.extend_i32_u` to `i64.const 0` (12 goldens; now one script rewrite, reported twice);
(3) Task 7 Files omitted four test files holding `Params(` or `CallIndirect` (and a grep to stage by); (4) `gate_big`
and `uncompiled` are private to `gate.rs` (made `pub(super)` in Task 7); (5) the count probes' "delta against base"
for a term that is `interpreted` (now no delta, and `loop-icount.sh step3` added at Task 11); (6) Task 11's and Task
12's fixtures were prose with no term (source text and a fallback now).

Round 8 (22 findings: 5 material, 17 minor; all applied, the two proportion findings in part): the material ones were (1) the `doubling_12` stop in Tasks 7 and 11 named `census_gate_work`, which never prints it (only `gate_work_by_shape` does; both runs now named, and the rule is in Global Constraints); (2) Task 10's O3 pad test read a `CallRule` accessor that cannot exist (the rules are locals of `proof_open`'s closures; Task 10 now extracts `pad(e, own)` as the seam); (3) two contradictory wrapper rules, and bare `-p tatic` runs in Tasks 3, 4, 7 (`print_baseline_rows`) (one rule now, `-Name` convention stated once); (4) Task 0 Step 2 asserted "installed" and then handled "not installed" (installed is now printed, never asserted); (5) Task 5's two memory-threading tests needed a memory-changing row that exists only at Task 11 (moved there, Spec deviation 8). Skipped parts of the proportion findings: the trims of Task 7 Files and Step 2 (their line cites and site lists are executor-facing and not only spec restatement), folding "Calls this plan made" into "Spec deviations" (cross-referenced by name), and moving the Review log to the commit message (the task requires the log here).
