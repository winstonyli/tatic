---
status: active
---

# A non-tail `If` in the source reading: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `proof/gate.rs#parse` reads an `If` in any position, so `calls_a_capturing_closure_picked_by_if` is `Accepted`
and `VERDICTS` reads 35 / 5 / 0.

**Architecture:** delete `parse`'s `tail` flag (J0). The continuation stays copied into both arms on the source side, as
the machine already copies its rest. No new type, module or seam; the rest is tests and docs.

**Tech Stack:** Rust workspace (`crates/tatic`, `crates/tatic-wasm`), the repo's bash guards.

**Spec:** `docs/superpowers/specs/2026-11-16-non-tail-if-in-the-source-reading-design.md` (approved 2026-11-16).

## Global Constraints

- Every cargo run goes through the wrapper, from bash: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name s1-<x> -Affinity CFF -Command "cargo test -j 10 -p tatic ..."`.
- Before each commit: `git diff --stat`, then `bash scripts/check/<name>_check.sh < /dev/null` for tour, cite, size,
  test_placement, layout, stack_literal, catch_unwind, raw, front_matter and doc_index; commit with explicit pathspecs;
  the message ends with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.
- `proof/tests/gate.rs` is 913 lines and the limit is 1000 (`size_check.sh`): Task 2 adds at most about 80.

## Review Focus

Inputs the spec implies but its Checks do not name, each pinned in Task 2 Step 1: an `If` in a self call's argument,
and a non-tail `If` nested in a non-tail `If`'s arm. The rest (closures allocated in arms, the work cliff, a call in an
arm) are spec Checks, in Tasks 2 and 3.

---

### Task 1: Delete the flag and flip the pins

**Files:**
- Modify: `crates/tatic/src/proof/gate.rs` (`parse`, `source_fn`, `parse`'s doc comment)
- Modify: `crates/tatic-wasm/src/machine/source.rs` (`Src`'s doc comment, "in tail position")
- Modify: `crates/tatic/src/proof/tests/baseline.rs` (`VERDICTS` row, the refused-at test)
- Modify: `crates/tatic/src/proof/tests/gate.rs` (`what_cps_cannot_take_is_not_covered`)
- Modify: `crates/tatic/src/jit/tests.rs` (`an_operand_if_installs_through_the_chain`)
- Modify: `crates/tatic/tests/golden/gate_work_census.txt` (regenerated)

**Interfaces:** Produces `fn parse<'t>(rd: &Reading<'_, 't>, h: Hash) -> Option<Src<'t>>`.

- [ ] **Step 0:** the spec and this plan `status: active` (committed with Task 1).
- [ ] **Step 1: Flip the pins first.**
  - `baseline.rs`: `("calls_a_capturing_closure_picked_by_if", Kind::Accepted)`.
  - Rename `the_capturing_if_row_is_refused_at_its_non_tail_if` to `the_capturing_if_row_is_read`; assert
    `unread_positions(<with_if text>)` is empty; drop the `without` half; its doc comment says the row's `if` is read
    like any other position (no "`parse` takes an `If` only in tail position").
  - `gate.rs` test: delete the "an If in an operand" and "an If in a condition" cases; keep the rest as is.
  - `jit/tests.rs`: rename to `an_operand_if_installs_through_the_gate`; the `gate(..)` call moves onto a thread
    built with `stack_size(tatic_kernel::CHECK_STACK)` (`big` is not reachable from `jit`), which builds its own
    store and fragment (neither is `Clone`) and returns only the verdict; assert
    `Verdict::Accepted`; keep the eval loop and `compiled == 1` (the kernel fallback installs either way, so only the
    verdict pins the change).
- [ ] **Step 2: Run them, expect 3 failures** (`verdicts_match`, `the_capturing_if_row_is_read`,
  `an_operand_if_installs_through_the_gate`): `cargo test -j 10 -p tatic --lib -- verdicts_match the_capturing_if_row an_operand_if`.
  (`census_gate_work` also fails until Step 4; it is not in the filter.)
- [ ] **Step 3: Delete the flag.** `parse(rd, h)`: `sub` becomes `|h| parse(rd, h)`, `all` maps `parse(rd, a)`, every
  `sub(x, _)` becomes `sub(x)`, the `If` arm loses `if tail`, `source_fn` calls `parse(&rd, body)`. Doc comment: "`h` as
  a `Src`." plus the existing `None` sentence. `source.rs` doc: "`If`s on a comparison" (drop "in tail position").
- [ ] **Step 4: Regenerate the census golden.** `-Command "set UPDATE_GOLDEN=1&& cargo test -j 10 -p tatic --lib census_gate_work"`
  (the wrapper runs `cmd`); `git diff` of `gate_work_census.txt` must show exactly one added line (row A), 34 lines to
  35; `gate_work_shape.txt` unchanged. If row A fails the test's `ok` or stated-type assert rather than the golden,
  stop and report.
- [ ] **Step 5: Full suites.** `cargo test -j 10 -p tatic -p tatic-wasm --no-fail-fast`: all pass.
- [ ] **Step 6: Guards, commit** `feat(gate): read an If in any position (s1, decision g1)`.

### Task 2: New positive, cliff and print tests

**Files:**
- Modify: `crates/tatic/src/proof/tests/gate.rs` (two tests and `seq`)
- Modify: `crates/tatic/src/jit/tail_rule_tests.rs` (one test)

**Interfaces:** Consumes Task 1's `parse`. Uses the file's `big`, `applies_like_eval`, `MAX_GATE_WORK`.

- [ ] **Step 1: `non_tail_ifs_are_read`** in `proof/tests/gate.rs`, inside `big`. For each text, `try_compile` then
  `gate` is `Verdict::Accepted`, and `applies_like_eval(&s, h, ..)` at the argument lists 12, 5 and -3 (each repeated
  to the term's arity):
  - `\a b. if (if a < b then a else b) < 1 then 1 else 0`
  - `rec f n = 1 + (if n <= 0 then 0 else f (n - 1))`
  - `rec f n = if n <= 0 then 0 else f (if n < 5 then n - 1 else n - 2)`
  - `\a b. 1 + (if a < b then 2 * (if b < a then a else b) else b)`
  A text that is not `Accepted` is reported with its verdict, not dropped from the test.
- [ ] **Step 2: `sequential_non_tail_ifs_meet_the_work_cap`.** `fn seq(k: usize) -> String` copied from
  `docs/superpowers/spikes/2026-11-16-s1-non-tail-if-spike-j0.patch` (`s1_sweep.rs`), compiled unspecialised
  (`try_compile`, as the sweep's figures were). Inside `big`: `seq(9)` is
  `Accepted`; `seq(11)` is `Verdict::NotCovered(format!("over the work budget of {MAX_GATE_WORK}"))`. Doc comment: the
  copied continuation doubles per sequential `If` (doc 15, "A non-tail If in the source reading: a spike").
- [ ] **Step 3: `a_call_in_a_non_tail_if_arm_prints_call`** in `jit/tail_rule_tests.rs`, after
  `tail_rule_prints_both_forms_in_one_body`: `try_compile` of `rec f n = 1 + (if n <= 0 then 0 else f (n - 1))`;
  `wat.matches("return_call $f").count() == 0`, `wat.matches("call $f").count() == 1`, and the `call $f` index lies
  between the first `if` and the next `end` after it.
- [ ] **Step 4: Run** `cargo test -j 10 -p tatic --lib -- non_tail_ifs_are_read sequential_non_tail_ifs a_call_in_a_non_tail_if_arm`
  (pass); guards; commit `test(gate): non-tail Ifs read, their work cliff, and their arms' calls`.

### Task 3: Mutants of row A's specialised entry

**Files:** Modify `crates/tatic/src/proof/tests/gate_mutants.rs` (one test).

**Interfaces:** Uses `census_subject`, `code_of`, `row`, `splice_at`, `check`, `Walk`, `Shape`.

- [ ] **Step 1: `the_capturing_if_rows_mutants_are_rejected`.** `let i = census().iter().position(|(n, ..)| *n ==
  "calls_a_capturing_closure_picked_by_if").unwrap()`, subject `&|| census_subject(i).unwrap()`; print `code_of` of its
  `census_subject` once and build each mutant at the printed position (`splice_at` at the top level; an arm by
  rebuilding its `Ins::If`), not by first-match `mutate`. Each is `check(..., Walk)` unless noted:
  1. the `If`'s arms swapped;
  2. `row("lt")` replaced by `row("le")`;
  3. in the then arm, the `get` of the stored `x` (not an address `get`) replaced by `konst(7)`;
  4. the call after the `If` dropped (its layer, Walk or Shape, pinned from the first run) and, separately, aimed at another position
     of the same arity if the printed module has one (if not, the test's comment says so).
  An `Accepted` mutant is a finding: stop and report it.
- [ ] **Step 2: Run** `cargo test -j 10 -p tatic --lib -- the_capturing_if_rows_mutants` (pass); guards; commit
  `test(gate): mutants of the capturing-if row are rejected`.

### Task 4: Docs

**Files:** `docs/tier-cycle/15-the-jit-and-the-target-machine/40-a-non-tail-if-in-the-source-reading-a-spike.md`
(new), `docs/tier-cycle/README.md`, `PARKED.md`, doc 36 and doc 33 in the same folder,
`docs/decisions/2026-11-10-v08-shape-and-any-backend.md`, the spec and this plan (front matter).

- [ ] **Step 1: Section 40**, titled "A non-tail If in the source reading: a spike (2026-11-16)", with exactly the
  contents the spec's Docs bullet lists (J0's table, J, the corpus figures, the walk memo, a3, a3k, k1b), each with
  its runs and patch; prose, not bullets of numbers alone. Its README line after section 39's.
- [ ] **Step 2: PARKED.** Replace "A non-tail `If` in the source reading (decision g1, 2026-11-15)" with "A join
  continuation at a non-tail `If`" (what, why parked: decision g1 of 2026-11-16, trigger as the spec's D1, evidence
  section 40 by name, status parked). Add "A proved tail call" with the spec's Docs text (what, why parked: decision e1
  of 2026-11-16, trigger: s1 landed, evidence section 40, its open points, status parked).
- [ ] **Step 3: Doc 36, doc 33, the decision doc**, each edit exactly as the spec's Docs list says.
- [ ] **Step 4:** the spec and this plan `status: done`; guards; commit
  `docs: s1 landed (section 40, PARKED, doc 36)`.

## End-state fit

- `proof/gate.rs#parse` (Task 1) reads by shape alone, like `cps`, the machine and the lowering; it replaces the tail
  rule and deletes the `tail` parameter and its plumbing. Nothing else in the code changes.
- Docs: section 40 is the one home of the spikes' evidence; PARKED and doc 36 link to it by name.
