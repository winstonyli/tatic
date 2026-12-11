---
status: done
---

Executed 2026-12-11 (c50531b7, 4b8eb0de, fcced3f6, 11a2f0c0, 000e7e98, then the docs commit) with these departures;
the result is in `docs/tier-cycle/`, "The distribute step (2026-12-11)".

- The replays ran from a copy of the built test exe, so the tree could change while they ran.
- Task 4 met three failures it did not list, each a pin on closure code that distribution removes: the dispatch rows
  of `gate_work_by_shape` and `gate_work_is_linear_in_sequenced_dispatches` now compile from the source (as spec
  Testing 7 has the gate mutants do; the golden did not move), and the decompile mutation test also mutates each
  source's own module and reads two calls of equal combinators as the same value.
- A fourth pin moved outside the plan's list: the over-application fuzz reads 0 of 300 terms over the table cap (4),
  and installs 296 (116).
- The pipeline baseline has 183 terms accepted over the 2^21 cap at 2^23, where y2's sources had 182.
- The whole-branch review found no soundness defect; its fixes: the pipeline replay writes the form installed and the
  specialised tree size (the tree-cap claim had no measurement), an `eval` comparison test for error order, the
  over-application fuzz pins its install count, and doc wording.

# Distribute step Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make `App(If(c, t, e), a) -> If(c, App(t, a), App(e, a))` a checked certificate step, which the specialiser emits for every `if`-headed call, so the pipeline installs the specialised term where it now installs the source.

**Architecture:** The trusted checker (`crates/tatic/src/verify/spec_check.rs`) gains `Step::Dist` and its contraction `dist`, after a no-behaviour split that gives each kind its own contraction function and `Step::redex`. The untrusted specialiser (`crates/tatic/src/jit/specialise.rs`) finds `if`-headed spines in its one search loop and pushes their arguments through the head's `if`s one step at a time. The pipeline (`compile_candidate`) and the `Shape::OtherCall` decline sites do not change.

**Tech Stack:** Rust (crate `tatic`, `cargo test -p tatic`), Python 3 for the census scripts (`python -P`), `~/.claude/runs/run.ps1` for recorded runs.

**Spec:** `docs/superpowers/specs/2026-12-11-distribute-step-design.md`

## Global Constraints

- Tracked files are CRLF in the worktree. Edit them with the Edit tool. Never use `sed -i` or `cargo fmt`.
- Run `bash scripts/check/all.sh` before each commit.
- A `.rs` file stays under 1000 lines, and a file's inline test items stay under 300 lines.
- The checker file imports only `crate::lang::term` and std. It also imports `hashbrown`, as at HEAD; `the_checker_imports_nothing_but_term` enforces the forbidden list.
- Builds use their own `CARGO_TARGET_DIR` under `%LOCALAPPDATA%\cargo-targets\`. Every bash block below starts with `export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist"`.
- Runs over a minute go through `~/.claude/runs/run.ps1` with `-Affinity CFF`.
- Commit with explicit pathspecs. The message ends with the session's attribution line (`Co-Authored-By: ...`), as the session's instructions give it; the commands below show it as `<attribution line>`.
- Never push or merge.
- Python never reads stdin: write a script file and run `python -P f.py < /dev/null`.
- Work in the worktree `C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f` on branch `dec-fast`.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| Pipeline replay switch | `crates/tatic/src/gate/tests/replay.rs#replay` (`pipeline: bool`), read once in `census_replay` from `TATIC_REPLAY_PIPELINE` | the spike patch's replay hunk (the patch stays as a record) | nothing |
| Census input | docs/runs/2026-12-11/census-fr.tsv, made by docs/runs/2026-12-11/scripts/census_dedup.py | the input in the run folder `%LOCALAPPDATA%\claude-runs\tatic\2026-12-03-gatecov-census-fr`, which is not in the repo | nothing |
| `Step::redex` | `spec_check.rs`, `impl Step` | the or-pattern naming every kind (`check`, `crates/tatic/src/gate/tests/baseline.rs#every_mutated_curry_trace_is_rejected_unless_it_reorders_the_same_steps`) | both or-patterns |
| `beta_v` | `spec_check.rs`, a sibling of `eta` | the βv arm written inline in `check`'s loop | the inline arm |
| `Step::Dist`, `dist` | `spec_check.rs` | nothing (a third rule) | nothing |
| Checker header | `spec_check.rs` lines 1-26 | "Why βv and η, and nothing more" | the two-rule wording |
| `find_spine` accepts an `if` head | `specialise.rs#find_spine`, through a new `if_headed` | nothing | nothing |
| `distribute`, `next_dist`, `dist_contract` | `specialise.rs`, beside `instantiate` and `replace` | nothing (the spike's round loop is never built) | nothing |
| Replay oracle `Dist` arm and seen-set | `specialise.rs#replay` (`#[cfg(test)]`) | the bare recursive `contains` | the BetaV-only `let … else` |
| Fallback fixture | `crates/tatic/src/jit/compile/tests.rs#a_checked_specialisation_that_does_not_compile_falls_back_to_h` | the corpus term `over_application_if_between_closures` as its fixture | the old comment and fixture |
| Mutant subjects that need closures | `crates/tatic/src/gate/tests/gate.rs#uncompiled`, generalised to take a builder (`unspecialised`) | `compiled(..)` at the three closure-carrying subjects of `step2_scratch_mutants_are_rejected` and `step3_memory_mutants_are_rejected` | `uncompiled(src)` as a separate path (it becomes a call of `unspecialised`) |
| Fuzz counter | `crates/tatic/tests/compile_fuzz.rs#specialisation_is_checked_and_preserves_meaning_on_random_terms`, a `distributed` count | nothing | nothing |
| `retargeted` | `crates/tatic/src/verify/spec_check/tests.rs`, beside the mutation test | the inline `Step::BetaV { redex: other }` retarget | that inline construction |
| `dist_accept.py` | docs/runs/2026-12-11/scripts/dist_accept.py (created by Task 5), beside the census scripts | nothing (`r1_compare.py`'s ratio covers every row accepted both ways, not the changed ones) | nothing |
| Moved pins | `baseline.rs#BASELINE` (3 rows), `crates/tatic/tests/golden/gate_work_census.txt` (3 lines), any `_specialised` golden whose trace gains a `Dist` | their current values | nothing |
| Docs | listed in Task 6 | two-rule wording; `PARKED.md`'s "Calls headed by an `if`" | that `PARKED.md` entry, moved to finding 46 (docs/tier-cycle/15-the-jit-and-the-target-machine/46-the-distribute-step.md) |

## Review Focus

1. **Walk order:** an inner `if`'s step emitted before its outer one. Pinned by `jit::specialise::tests::if_headed_calls_distribute_to_their_hand_built_forms` (nested and shared-arm rows, which compare the trace kinds), and by the planted bug in Task 4.
2. **Stale redex list:** a step rewrites every occurrence, so the next redex must be read off the current head and the remaining arguments. Pinned by `jit::specialise::tests::the_walk_reads_each_redex_off_the_current_head` (the second argument holds the first's redex; an arm holds an equal copy of an earlier redex) and by the shared-arm row of Focus 1.
3. **Checker shape:** a contraction the checker must refuse. That is a head that is not an `if`, a redex that is not an application or does not occur, and the swapped-arms, missing-argument and argument-on-condition claims. Pinned by `verify::spec_check::tests::rejects_a_dist_step_off_its_shape` and by the mutation test's retargeted `Dist` steps.
4. **Limits mid-spine:**
   - A trace cut at `MAX_STEPS` inside a spine must be a valid prefix. Pinned by `jit::specialise::tests::a_trace_cut_at_max_steps_mid_spine_is_a_valid_prefix`.
   - A distributed form past `MAX_TREE_NODES` must fall back to the source. Pinned by `jit::compile::tests::a_checked_specialisation_that_does_not_compile_falls_back_to_h`.
5. **Typing one way:** a distributed form of a typed source, including one whose constant condition leaves an ill-typed arm dead, must type. Pinned by `jit::specialise::tests::distributed_forms_are_typed_whenever_their_sources_are`.

---

### Task 1: The replay switch and the census input

**Files:**
- Modify: `crates/tatic/src/gate/tests/replay.rs`
- Create: `docs/runs/2026-12-11/scripts/census_dedup.py`
- Create: `docs/runs/2026-12-11/census-fr.tsv`
- Modify: `docs/superpowers/specs/2026-12-11-distribute-step-design.md` (front matter `status: active`)
- Modify: `docs/superpowers/plans/2026-12-11-distribute-step.md` (front matter `status: active`)
- Test: `crates/tatic/src/gate/tests/replay.rs` (new test)

**Interfaces:**
- Consumes:
  - `crate::jit::compile::compile_specialised(store: &TermStore, h: Hash) -> Option<Compiled>`, with `Compiled { frag, specialised: Option<(TermStore, Hash)> }`
  - `crate::jit::compile::try_compile`
  - `crate::gate::{gate_within, Verdict, MAX_GATE_WORK}`
  - `crate::support::samples::over_application_pap_producing_root(s: &mut TermStore) -> Hash`
  - `crate::lang::syntax::print(store: &TermStore, h: Hash) -> String`
- Produces:
  - `fn replay(text: &str, want: &str, budget: u64, pipeline: bool) -> (String, String, u64, usize)`. With `pipeline`, it compiles through `compile_specialised` and gates the term it installs: the specialised `(store, term)` if any, else the source. Without it, it does what it does now.
  - `census_replay` reads `TATIC_REPLAY_PIPELINE` once (set means `true`) and passes it through.

- [ ] **Step 0: Check the starting tree, and warm the build.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && git status --short -- crates && git log --oneline -1
  ```
  - Expected: the branch is `dec-fast` and `git status --short -- crates` prints nothing. If code is modified, stop and ask.
  - `PARKED.md`, `docs/runs.md` and the spike patch are committed together with the spec and this plan before the plan starts. Rows that `run.ps1` appends to `docs/runs.md` during the plan stay uncommitted until Task 6.
  - Warm the build before the first cargo command (a cold build of the crate takes several minutes and must not run as a bare cargo call):
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name dist-warm -Affinity CFF -Command 'cargo test -p tatic -j 10 --lib --no-run'
  ```

- [ ] **Step 1: Write the failing test** at the end of `replay.rs`:
  ```rust
  /// The pipeline switch gates the term the pipeline installs: `over_application_pap_producing_root` installs
  /// specialised (`baseline.rs#BASELINE`, `specialised: 1`), and its gate verdict there is `Accepted`.
  #[test]
  fn a_pipeline_replay_gates_the_term_the_pipeline_installs() {
      let mut s = TermStore::new();
      let h = crate::support::samples::over_application_pap_producing_root(&mut s);
      let (text, hex) = (crate::lang::syntax::print(&s, h), h.to_hex().as_str().to_string());
      let (verdict, why, work, bytes) = replay(&text, &hex, MAX_GATE_WORK, true);
      assert_eq!((verdict.as_str(), why.as_str()), ("Accepted", ""));
      assert!(work > 0 && bytes > 0, "work {work}, bytes {bytes}");
  }
  ```

- [ ] **Step 2: Run it and see it fail.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib a_pipeline_replay_gates 2>&1 | tail -5
  ```
  Expected: a compile error, `this function takes 3 arguments but 4 arguments were supplied`.

- [ ] **Step 3: Implement the signature above.**
  - Fold in the spike's hunk (`docs/superpowers/spikes/2026-12-10-m1-binder-dup-spike.patch`, the `replay.rs` hunk), with `pipeline` in place of the in-thread `std::env::var` read.
  - Move `pipeline` into the spawned closure with the other owned values.
  - In `census_replay`, add `let pipeline = std::env::var_os("TATIC_REPLAY_PIPELINE").is_some();` and print it in the closing `println!`, as `pipeline {pipeline}`.
  - Add `[TATIC_REPLAY_PIPELINE=1]` to the module doc's command line, with one sentence: "With `TATIC_REPLAY_PIPELINE` set, each term goes through `compile_specialised` and the gate checks the term it installs."

- [ ] **Step 4: Run it and see it pass.** Same command as Step 2. Expected: `test result: ok. 1 passed`.

- [ ] **Step 5: Write the dedup script** `docs/runs/2026-12-11/scripts/census_dedup.py`. Its first lines are the header that `script_header_check.sh` requires:
  ```python
  # census_dedup.py IN OUT: the census input of the distribute step's acceptance (spec
  # docs/superpowers/specs/2026-12-11-distribute-step-design.md, "Acceptance"): the rows of IN (a census tests.tsv,
  # the term's hash in the first cell, its printed text in the last), first row of each distinct hash, in file order.
  # Prints the row count.
  import io, sys
  seen, out = set(), []
  for line in io.open(sys.argv[1], encoding='utf-8', newline=''):
      key = line.split('\t', 1)[0]
      if line.strip() and key not in seen:
          seen.add(key)
          out.append(line)
  io.open(sys.argv[2], 'w', encoding='utf-8', newline='').writelines(out)
  print(len(out))
  ```

- [ ] **Step 6: Make the input.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && python -P docs/runs/2026-12-11/scripts/census_dedup.py "$LOCALAPPDATA/claude-runs/tatic/2026-12-03-gatecov-census-fr/tests.tsv" docs/runs/2026-12-11/census-fr.tsv < /dev/null
  ```
  Expected: `1806`, and the file is about 1.58 MB. Any other count: stop and report.

- [ ] **Step 7: Set the spec's and this plan's front matter** to `status: active`.

- [ ] **Step 8: Commit.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && bash scripts/check/all.sh && git add crates/tatic/src/gate/tests/replay.rs docs/runs/2026-12-11/scripts/census_dedup.py docs/runs/2026-12-11/census-fr.tsv docs/superpowers/specs/2026-12-11-distribute-step-design.md docs/superpowers/plans/2026-12-11-distribute-step.md && git diff --cached --stat && git commit -m "$(printf 'The census replay through the pipeline (TATIC_REPLAY_PIPELINE), and the census input of the distribute step'"'"'s acceptance (1806 rows)\n\n<attribution line>')"
  ```
  Then record the commit: `git rev-parse --short HEAD`. It is the "before" of Task 5.

- [ ] **Step 9: Run the two "before" replays** on this commit, one after the other, before any edit for Task 2. The build reads the tree, so no file may change until both have ended. Each is expected to take 10-30 min.
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
  export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist"
  export TATIC_REPLAY_IN="$(cygpath -w "$PWD/docs/runs/2026-12-11/census-fr.tsv")"
  export TATIC_REPLAY_PIPELINE=1
  unset TATIC_REPLAY_BUDGET
  powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name dist-pipe-base -Affinity CFF -Detach -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && cargo test -p tatic -j 4 --lib census_replay -- --ignored --test-threads 1'
  ```
  Take the raw dir from the printed line with `sed -n 's/^run [^ ]* started: .*, raw //p'`. Then arm a background watcher (Bash `run_in_background`) with a deadline:
  ```bash
  d="<raw dir>"; deadline=$((SECONDS+3600)); until ! grep -q '"end": *null' "$d/run.json" || [ $SECONDS -gt $deadline ]; do sleep 20; done; grep -E '"(exit|headline)"' "$d/run.json"
  ```
  When it ends, run the second replay the same way, with `export TATIC_REPLAY_BUDGET=8388608` and `-Name dist-pipe-base23`.
  - Expected for each: exit 0; the headline `cargo test: 1 passed, 0 failed (1 binaries)`; `replay.tsv` with 1806 lines.
  - Check the line count with `wc -l "<raw dir>/replay.tsv"`.
  - Any other result: stop and report.
  - The rows these runs write in `docs/runs.md` are committed in Task 6.

### Task 2: The no-behaviour split of the checker loop

**Files:**
- Modify: `crates/tatic/src/verify/spec_check.rs`
- Modify: `crates/tatic/src/gate/tests/baseline.rs` (line 468, the or-pattern)
- Test: `crates/tatic/src/verify/spec_check/tests.rs`

**Interfaces:**
- Consumes: `fn beta(s: &mut TermStore, body: Hash, v: Hash) -> Hash` and `fn eta(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str>` (both in `spec_check.rs`).
- Produces:
  - `impl Step { pub fn redex(self) -> Hash }`: the redex of any kind.
  - `fn beta_v(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str>`: the βv arm moved out of the loop, with its three reasons unchanged ("redex is not an application", "redex head is not a lambda", "redex argument is not a value"). Its doc comment carries the loop's "A `Var` here is bound, since the source is closed."
  - `check`'s loop becomes: occurs; `let contracted = match *step { Step::BetaV { redex } => beta_v(&mut s, redex), Step::Eta { redex } => eta(&mut s, redex) }`, with `Err(reason)` returning `fail(i, reason)`; replace every occurrence; count nodes.

- [ ] **Step 1: Write the failing test** in `spec_check/tests.rs`, after `an_empty_trace_accepts_only_the_source_term`:
  ```rust
  #[test]
  fn step_redex_names_the_redex_of_every_kind() {
      let mut s = TermStore::new();
      let r = s.lit(1);
      assert_eq!(Step::BetaV { redex: r }.redex(), r);
      assert_eq!(Step::Eta { redex: r }.redex(), r);
  }
  ```

- [ ] **Step 2: Run it and see it fail.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib step_redex_names 2>&1 | tail -5
  ```
  Expected: `no method named 'redex' found for enum 'Step'`.

- [ ] **Step 3: Implement the interfaces.**
  - In `check`, use `let redex = step.redex();` in place of the or-pattern.
  - In `baseline.rs:468`, use `t.iter().map(|s| s.redex())`.
  - No reason string, order of checks or limit changes.

- [ ] **Step 4: Run the checker's and the curry's tests and see them pass.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib -- spec_check specialise every_mutated_curry 2>&1 | grep -E "test result|FAILED|panicked"
  ```
  Expected: `test result: ok`, with the same passed count as at HEAD plus 1.

- [ ] **Step 5: Commit.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && bash scripts/check/all.sh && git add crates/tatic/src/verify/spec_check.rs crates/tatic/src/verify/spec_check/tests.rs crates/tatic/src/gate/tests/baseline.rs && git diff --cached --stat && git commit -m "$(printf 'spec_check: each step kind'"'"'s contraction in its own function (beta_v beside eta), Step::redex for the or-patterns; no behaviour change\n\n<attribution line>')"
  ```

### Task 3: The step

**Files:**
- Modify: `crates/tatic/src/verify/spec_check.rs`
- Modify: `docs/TOUR.md` (lines 124 and 193, plus a new glossary entry)
- Test: `crates/tatic/src/verify/spec_check/tests.rs`

**Interfaces:**
- Consumes: `Step::redex`, `beta_v`, `eta` (Task 2); `TermStore::{app, if_, abs, var, lit, prim}`.
- Produces:
  - `Step::Dist { redex: Hash }`, documented like its siblings: "Distribute the argument of the `if`-headed call `redex`, an `App(If(c, t, e), a)`, into the arms: `If(c, App(t, a), App(e, a))`. Every occurrence is rewritten in one pass, as for `BetaV`."
  - `fn dist(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str>`, with reasons `"redex is not an application"` and `"redex head is not an if"`.
  - `Step::redex` and `check`'s match each gain the `Dist` arm.
  - The header (lines 1-26) states three rules. Line 2 becomes "a trace of βv, distribute and η steps". "Why βv and η, and nothing more" becomes "Why βv, η and distribution, and nothing more", with one new paragraph giving the spec's "Why the step is sound" in its own words:
    - `eval` runs `c`, then the chosen arm, then `a`, then the application, in both forms;
    - `a` runs exactly once and after `c` and the arm;
    - no binder is crossed, so nothing is shifted and a closed term stays closed;
    - there is no side condition.
    - Also extend the `has_free_var` comment in `check` from "βv keeps a term closed" to "every step keeps a term closed".
  - `docs/TOUR.md`:
    - line 124 ("Eta step"): "the checker's one step that is not a beta-v contraction" becomes "one of the checker's two steps that are not a beta-v contraction";
    - line 193 ("Specialisation trace"): "the list of beta-v (and, for a curry, eta) steps" becomes "the list of beta-v and distribute (and, for a curry, eta) steps";
    - after the "Eta step" entry, add: "- **Distribute step**: contracting `((if c t e) a)` to `(if c (t a) (e a))`; sound in every context with no side condition, since `eval` runs the condition, the arm and then the argument once in both. `crates/tatic/src/verify/spec_check.rs#dist`".

- [ ] **Step 1: Write the failing tests** in `spec_check/tests.rs`, after `an_eta_step_over_a_shared_doubling_chain_is_prompt`:
  ```rust
  fn one_dist(s: &TermStore, h: Hash, redex: Hash, claimed: Hash) -> Result<(), CheckError> {
      check(s, h, &[Step::Dist { redex }], claimed)
  }

  /// `(if c t e) a` and its distributed form `if c (t a) (e a)`, built in `s`.
  fn dist_pair(s: &mut TermStore, c: Hash, t: Hash, e: Hash, a: Hash) -> (Hash, Hash) {
      let head = s.if_(c, t, e);
      let (ta, ea) = (s.app(t, a), s.app(e, a));
      (s.app(head, a), s.if_(c, ta, ea))
  }

  #[test]
  fn accepts_a_dist_step_on_its_exact_shape() {
      let mut s = TermStore::new();
      let (v0, one, two, three, zero) = (s.var(0), s.lit(1), s.lit(2), s.lit(3), s.lit(0));
      let id = s.abs(v0);
      let inc_body = s.prim(PrimOp::Add, v0, one);
      let inc = s.abs(inc_body);
      // a value argument, a call, and a division that fails: the argument is never required to be a value
      let call = s.app(id, three);
      let div = s.prim(PrimOp::Div, one, zero);
      for a in [two, call, div] {
          let (redex, want) = dist_pair(&mut s, one, id, inc, a);
          assert_eq!(one_dist(&s, redex, redex, want), Ok(()));
      }
      // under a binder: \w. (if w id inc) w  ->  \w. if w (id w) (inc w)
      let (redex, want) = dist_pair(&mut s, v0, id, inc, v0);
      let (h, claimed) = (s.abs(redex), s.abs(want));
      assert_eq!(one_dist(&s, h, redex, claimed), Ok(()));
      // two occurrences, one step: R + R  ->  D + D
      let (redex, want) = dist_pair(&mut s, one, id, inc, two);
      let (h, claimed) = (s.prim(PrimOp::Add, redex, redex), s.prim(PrimOp::Add, want, want));
      assert_eq!(one_dist(&s, h, redex, claimed), Ok(()));
  }

  #[test]
  fn rejects_a_dist_step_off_its_shape() {
      let mut s = TermStore::new();
      let (v0, one, two) = (s.var(0), s.lit(1), s.lit(2));
      let id = s.abs(v0);
      let inc_body = s.prim(PrimOp::Add, v0, one);
      let inc = s.abs(inc_body);
      let reason = |r: Result<(), CheckError>| r.unwrap_err().reason;
      // not an application
      let iff = s.if_(one, id, inc);
      assert_eq!(reason(one_dist(&s, iff, iff, iff)), "redex is not an application");
      // a head that is an Abs, a Var (under a binder) or a Prim
      let abs_head = s.app(id, two);
      assert_eq!(reason(one_dist(&s, abs_head, abs_head, two)), "redex head is not an if");
      let var_call = s.app(v0, two);
      let var_head = s.abs(var_call);
      assert_eq!(reason(one_dist(&s, var_head, var_call, var_head)), "redex head is not an if");
      let sum = s.prim(PrimOp::Add, one, two);
      let prim_head = s.app(sum, two);
      assert_eq!(reason(one_dist(&s, prim_head, prim_head, prim_head)), "redex head is not an if");
      // a redex that does not occur
      let (redex, want) = dist_pair(&mut s, one, id, inc, two);
      assert_eq!(reason(one_dist(&s, two, redex, want)), "redex does not occur in the current term");
      // a correct replay whose claim has the arms swapped, the argument missing from one arm, or the argument applied
      // to the condition
      let (ia, ea) = (s.app(id, two), s.app(inc, two));
      let swapped = s.if_(one, ea, ia);
      let missing = s.if_(one, ia, inc);
      let cond = s.app(one, two);
      let on_cond = s.if_(cond, ia, ea);
      for bad in [swapped, missing, on_cond] {
          assert_eq!(reason(one_dist(&s, redex, redex, bad)), "replay does not end at the claimed term");
      }
  }
  ```
  Also extend `step_redex_names_the_redex_of_every_kind` with `assert_eq!(Step::Dist { redex: r }.redex(), r);`.

- [ ] **Step 2: Run them and see them fail.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib dist_step 2>&1 | tail -5
  ```
  Expected: `no variant named 'Dist' found for enum 'Step'`.

- [ ] **Step 3: Implement the interfaces above.**

- [ ] **Step 4: Run the checker's tests and see them pass.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib spec_check 2>&1 | grep -E "test result|FAILED|panicked"
  ```
  Expected: `test result: ok`, with `accepts_a_dist_step_on_its_exact_shape`, `rejects_a_dist_step_off_its_shape` and `the_checker_imports_nothing_but_term` among the passes.

- [ ] **Step 5: Run `bash scripts/check/tour_check.sh`.** Expected: it passes.

- [ ] **Step 6: Commit.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && bash scripts/check/all.sh && git add crates/tatic/src/verify/spec_check.rs crates/tatic/src/verify/spec_check/tests.rs docs/TOUR.md && git diff --cached --stat && git commit -m "$(printf 'spec_check: Step::Dist, App(If(c, t, e), a) to If(c, App(t, a), App(e, a)), sound in every context with no side condition\n\n<attribution line>')"
  ```

### Task 4: The specialiser, its tests, fixtures and pins

One commit for all of it, so no commit leaves the suite red. Order: write every test, fixture and the subject switch, see them fail, implement, run the planted-bug check, run the whole suite, move the pins, rerun, commit.

**Files:**
- Modify: `crates/tatic/src/jit/specialise.rs`
- Modify: `docs/TOUR.md` (line 80, the flow)
- Test: `crates/tatic/src/jit/specialise/tests.rs`
- Modify: `crates/tatic/src/verify/spec_check/tests.rs` (the mutation test)
- Modify: `crates/tatic/tests/compile_fuzz.rs` (`specialisation_is_checked_and_preserves_meaning_on_random_terms`)
- Modify: `crates/tatic/src/jit/compile/tests.rs` (`a_checked_specialisation_that_does_not_compile_falls_back_to_h`)
- Modify: `crates/tatic/src/gate/tests/gate.rs` (`uncompiled`, plus a new `unspecialised`)
- Modify: `crates/tatic/src/gate/tests/gate_mutants.rs` (three subjects)
- Modify: `crates/tatic/src/gate/tests/baseline.rs` (`BASELINE` rows of `over_application_if_between_closures`, `tail_recursive_loop_with_if_between_closures_self_call_arg` and `over_application_if_between_closures_of_params`)
- Modify: `crates/tatic/tests/golden/gate_work_census.txt` (lines 20, 22 and 37, by `UPDATE_GOLDEN=1`)
- Modify, only if they move: `crates/tatic/tests/golden/*_specialised.wat`

**Interfaces:**
- Consumes:
  - `Step::Dist` (Task 3), `compile::tree_size`, `compile::MAX_TREE_NODES` (private, reached from `compile::tests`), `specialise::curry` (`pub(crate)`)
  - `fn replace(s: &mut TermStore, t: Hash, target: Hash, with: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash`
  - `fn size(s: &TermStore, t: Hash) -> usize`
  - `unwind` (`jit/shape.rs#unwind_app_spine`)
  - `MAX_STEPS`, `MAX_NODES`
- Produces (all private to `specialise.rs`, so the child `tests` module reaches them):
  - `fn if_headed(s: &TermStore, spine: Hash) -> bool`: the spine's unwound head is an `If`.
  - In `find_spine`'s `go`, the self test becomes `!in_fn_pos && (reducible(s, t, memos) || if_headed(s, t))`. The order stays innermost first.
  - `fn dist_contract(s: &mut TermStore, redex: Hash) -> Hash`: `App(If(c, t, e), a)` to `If(c, App(t, a), App(e, a))`. It uses the specialiser's own constructors, never `spec_check`'s, and is `unreachable!` off that shape.
  - `fn next_dist(s: &TermStore, t: Hash, a: Hash, seen: &mut HashSet<Hash>) -> Option<Hash>`: the first node in pre-order from `t` (the then-arm before the else-arm), descending only through `if` arms, that is an `App(F, a)` with `F` an `if`. Each node is visited once.
  - `fn distribute(s: &mut TermStore, cur: Hash, head: Hash, args: &[Hash], trace: &mut Vec<Step>) -> Result<Hash, Hash>`. It works through the arguments in order. For argument `i`, the walk starts at `t = App(head, args[i])`, then repeats:
    1. `redex = next_dist(t, args[i])`;
    2. stop the whole walk if `trace.len() == MAX_STEPS`, or if the step would leave `cur` over `MAX_NODES`;
    3. `contracted = dist_contract(redex)`;
    4. apply `replace(redex -> contracted)` to `cur`, to `t` and to every `args[j]` with `j > i`;
    5. push `Step::Dist { redex }`.

    When no redex is left, `head = t` and the walk moves to the next argument. It returns `Ok(cur)` when every argument is through, and `Err(cur)` when a limit stopped it. `cur` is always the term after the last step taken.
  - `specialise`'s loop: after `unwind`, a head that is an `If` goes to `distribute`, which returns the new current term in both arms (`Ok(cur)`: every argument is through; `Err(cur)`: a limit stopped it). The loop assigns `cur` from either, and on `Err` then breaks `'spines`. Any other head takes the βv path unchanged.
  - `replay` (`#[cfg(test)]`) handles both kinds: `Step::Dist { redex }` checks the shape and calls `dist_contract`, and `Step::Eta` still returns `None`. Its `contains` takes a `&mut HashSet<Hash>` seen-set.
  - The module header names both steps: "It rewrites a term by βv steps that inline known closures, and distribute steps that push a call's arguments into the arms of the `if` at its head."
  - In `spec_check/tests.rs`, `fn retargeted(step: Step, redex: Hash) -> Step`: the same kind on another redex.
  - In `gate.rs`, `pub(super) fn unspecialised(build: &dyn Fn(&mut TermStore) -> Hash) -> (TermStore, Hash, CompiledFragment)`, which is `try_compile` on the source. `uncompiled(src)` becomes `unspecialised(&|s| source(s, src))`.
  - In the fuzz test, a counter `distributed` (seeds whose trace holds a `Step::Dist`), printed in the closing `eprintln!` and asserted `> 0`.
  - `docs/TOUR.md` line 80: "the untrusted beta-v specialiser" becomes "the untrusted specialiser (beta-v steps, and distribute steps for a call headed by an `if`)".

- [ ] **Step 1: Write the failing specialiser tests** in `specialise/tests.rs`, after `curry_declines_expansions_past_the_step_cap`. Terms use prefix syntax through `parsed`:
  ```rust
  /// The trace as one letter per step: B (βv), E (η), D (distribute).
  fn kinds(trace: &[Step]) -> String {
      trace.iter().map(|t| match t { Step::BetaV { .. } => 'B', Step::Eta { .. } => 'E', Step::Dist { .. } => 'D' }).collect()
  }

  /// `(source, its specialised form, the trace's kinds, the entry arity when the source is typed)`.
  fn dist_rows() -> Vec<(&'static str, &'static str, &'static str, Option<usize>)> {
      vec![
          // the head is an `if` only after a βv step
          ("(lam (z) ((lam (x) (if x (lam (y) (add y 1)) (lam (y) (sub y 1)))) z 7))", "(lam (z) (if z (add 7 1) (sub 7 1)))", "BDBB", Some(1)),
          // nested `if`s: the outer step first
          ("(lam (z) ((if (lt z 0) (if (eq z 5) (lam (y) (add y 1)) (lam (y) (add y 2))) (lam (y) (add y 3))) 7))",
           "(lam (z) (if (lt z 0) (if (eq z 5) (add 7 1) (add 7 2)) (add 7 3)))", "DDBBB", Some(1)),
          // If(c, J, J): one step for both arms
          ("(lam (z) ((if (lt z 0) (if (eq z 1) (lam (y) y) (lam (y) (add y 1))) (if (eq z 1) (lam (y) y) (lam (y) (add y 1)))) 7))",
           "(lam (z) (if (lt z 0) (if (eq z 1) 7 (add 7 1)) (if (eq z 1) 7 (add 7 1))))", "DDBB", Some(1)),
          // inside a `Rec` body
          ("(rec f (n) (if (le n 0) n ((if (lt n 5) (lam (y) (f (sub y 1))) (lam (y) (f (sub y 2)))) n)))",
           "(rec f (n) (if (le n 0) n (if (lt n 5) (f (sub n 1)) (f (sub n 2)))))", "DBB", Some(1)),
          // a constant condition leaves an ill-typed arm dead
          ("((if (lt 0 1) (lam (y) (add y 1)) 5) 7)", "(if (lt 0 1) (add 7 1) (5 7))", "DB", Some(0)),
          // variable arms: called parameters, so untyped
          ("(lam (f g x) ((if (lt x 0) f g) x))", "(lam (f g x) (if (lt x 0) (f x) (g x)))", "D", None),
      ]
  }

  #[test]
  fn if_headed_calls_distribute_to_their_hand_built_forms() {
      for (src, want, steps, _) in dist_rows() {
          let (s, h) = parsed(src);
          let sp = specialise_checked(&s, h);
          assert_eq!(sp.term, parsed(want).1, "{src}");
          assert_eq!(kinds(&sp.trace), steps, "{src}");
      }
  }

  #[test]
  fn distributed_forms_are_typed_whenever_their_sources_are() {
      for (src, _, _, arity) in dist_rows() {
          let Some(arity) = arity else { continue };
          let (s, h) = parsed(src);
          let sp = specialise_checked(&s, h);
          assert!(crate::verify::typing::well_typed(&s, h, arity).is_some(), "the source is typed: {src}");
          assert!(crate::verify::typing::well_typed(&sp.store, sp.term, arity).is_some(), "the distributed form is typed: {src}");
      }
  }

  /// `distribute` on `h`'s outer spine (`h` = `(lam (z) spine)`), bypassing the search: the search is innermost first,
  /// so it reduces these redexes before the outer spine, and only a direct call reaches the walk with them in place.
  fn walk_outer(src: &str) -> (TermStore, Hash, Hash, Vec<Step>) {
      let (mut s, h) = parsed(src);
      let &Term::Abs(spine) = s.resolve(h) else { panic!("{src} is not a lambda") };
      let (head, args) = unwind(&s, spine);
      let mut trace = Vec::new();
      let out = distribute(&mut s, h, head, &args, &mut trace).expect("under the limits");
      (s, h, out, trace)
  }

  #[test]
  fn the_walk_reads_each_redex_off_the_current_head() {
      let (f, g) = ("(lam (p q) (add p q))", "(lam (p q) (sub p q))");
      // the second argument holds the first's redex: the first step rewrites it there too
      let head = format!("(if (lt z 0) {f} {g})");
      let d = format!("(if (lt z 0) ({f} 7) ({g} 7))");
      let rows = [
          (format!("(lam (z) ({head} 7 ({head} 7)))"), format!("(lam (z) (if (lt z 0) ({f} 7 {d}) ({g} 7 {d})))"), "DD"),
          // an arm holds an equal copy of an earlier redex (a closed `J 7`, so its hash is the same under the binder)
          (format!("(lam (z) ((if (lt z 0) (if (lt 0 1) {f} {g}) (lam (y) (add y ((if (lt 0 1) {f} {g}) 7)))) 7))"),
           format!("(lam (z) (if (lt z 0) (if (lt 0 1) ({f} 7) ({g} 7)) ((lam (y) (add y (if (lt 0 1) ({f} 7) ({g} 7)))) 7)))"), "DD"),
      ];
      for (src, want, steps) in rows {
          let (s, h, out, trace) = walk_outer(&src);
          assert_eq!(kinds(&trace), steps, "{src}");
          assert_eq!(out, parsed(&want).1, "{src}");
          assert_eq!(check(&s, h, &trace, out), Ok(()), "{src}");
      }
  }

  #[test]
  fn a_trace_cut_at_max_steps_mid_spine_is_a_valid_prefix() {
      // MAX_STEPS - 1 βv redexes ahead of a two-argument if-headed call: the first argument's step is the last one the
      // budget allows, and the second argument stays on the new head
      let ahead = (0..MAX_STEPS - 1).map(|i| format!("((lam (x) x) {i})")).reduce(|a, b| format!("(add {a} {b})")).unwrap();
      let (f, g) = ("(lam (p q) (add p q))", "(lam (p q) (sub p q))");
      let (s, h) = parsed(&format!("(lam (z) (add {ahead} ((if (lt z 0) {f} {g}) 1 2)))"));
      let sp = specialise_checked(&s, h);
      assert_eq!(kinds(&sp.trace), format!("{}D", "B".repeat(MAX_STEPS - 1)));
      let reduced = (0..MAX_STEPS - 1).map(|i| i.to_string()).reduce(|a, b| format!("(add {a} {b})")).unwrap();
      assert_eq!(sp.term, parsed(&format!("(lam (z) (add {reduced} ((if (lt z 0) ({f} 1) ({g} 1)) 2)))")).1);
      assert!(crate::jit::compile::try_compile(&sp.store, sp.term).is_none(), "the term still holds an if-headed call");
  }
  ```

- [ ] **Step 2: Write the other failing tests, the fixture and the subject switch.**
  - **Mutation test** (`every_mutated_certificate_is_rejected_unless_it_really_replays_to_its_claim`):
    - Retarget every `BetaV` and `Dist` step with `retargeted`, keeping the kind: `let (Step::BetaV { redex } | Step::Dist { redex }) = t[i] else { continue };` and `m[i] = retargeted(t[i], other);`.
    - Count the Dist steps it meets, per term:
    ```rust
    let dists = |name: &str| crate::support::samples::corpus().into_iter().find(|(n, ..)| *n == name)
        .map(|(_, s, h)| crate::jit::specialise::specialise(&s, h).trace.iter().filter(|t| matches!(t, Step::Dist { .. })).count());
    assert!(dists("over_application_if_between_closures") > Some(0));
    assert!(dists("tail_recursive_loop_with_if_between_closures_self_call_arg") > Some(0));
    ```
  - **Fuzz test:** after `if !sp.trace.is_empty() { specialised += 1; }`, add `if sp.trace.iter().any(|t| matches!(t, spec_check::Step::Dist { .. })) { distributed += 1; }`. Add `{distributed} with a distribute step` to the `eprintln!`, and `assert!(distributed > 0, "no random term met a distribute step")`. Evidence that the generators reach the shape: the census's fuzz terms reach it after βv on 715 terms (`PARKED.md`, "Calls headed by an `if`"). If the count is 0, stop and report. Line 482's comment becomes "βv moves only values, which have no effects, and a distribute step keeps `eval`'s order (the condition, the arm, then the argument once), so neither can reorder or remove an error."
  - **Fallback fixture:** replace the body of `a_checked_specialisation_that_does_not_compile_falls_back_to_h` and its comment.
    ```rust
    // `f 10 3 E`, `f = \a b. if 0 < a then \c. .. else \c. ..`, `E` a non-value that is 12287 nodes as a tree and 15 as
    // a DAG. The specialiser distributes `E` into both arms, so the distributed form, and any curry of it, is over
    // MAX_TREE_NODES as a tree while the source is under it: `try_compile` declines the specialised term and the
    // pipeline compiles `h`.
    let mut t = String::from("(add 1 2)");
    let mut half = String::new();
    for i in 0..11 {
        if i == 10 {
            half = t.clone();
        }
        t = format!("(add {t} {t})");
    }
    let mut s = TermStore::new();
    let h = source(&mut s, &format!("((let (a 10) (lam (b) (if (lt 0 a) (lam (c) (add (add a b) c)) (lam (c) (add (sub a b) c))))) 3 (add {t} {half}))"));
    assert!(tree_size(&s, h) <= MAX_TREE_NODES, "the source is within the tree cap");
    let sp = crate::jit::specialise::specialise(&s, h);
    assert!(sp.trace.iter().any(|t| matches!(t, crate::verify::spec_check::Step::Dist { .. })));
    assert_eq!(crate::verify::spec_check::check(&s, h, &sp.trace, sp.term), Ok(()));
    assert!(tree_size(&sp.store, sp.term) > MAX_TREE_NODES, "h' is within the tree cap; this test needs a larger E");
    assert!(crate::jit::specialise::curry(&sp.store, sp.term).is_none_or(|c| tree_size(&c.store, c.term) > MAX_TREE_NODES));
    assert!(try_compile(&sp.store, sp.term).is_none());
    let c = compile_specialised(&s, h).expect("h compiles");
    assert!(c.specialised.is_none());
    assert_eq!(c.frag.wat(), try_compile(&s, h).unwrap().wat());
    ```
  - **Mutant subjects** in `gate_mutants.rs` (spec, Testing 7: these subjects compile from the source, since the specialised terms no longer carry closures): three subjects need a module that carries closures, which the source compiles to and the distributed form no longer does. They are `looped` (line 561), `held_head` (589) and `subject` in `step3_memory_mutants_are_rejected` (621). Switch each from `compiled(&…)` to `super::gate::unspecialised(&…)`. The gate checks the fragment against the term it was compiled from, so the verdicts the tests pin stay meaningful.

- [ ] **Step 3: Run them and see them fail.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib jit::specialise 2>&1 | grep -E "error|test result|FAILED|panicked" | head
  ```
  Expected: `cannot find function 'distribute' in this scope`.

- [ ] **Step 4: Implement the interfaces above, and see the targeted tests pass.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib -- jit::specialise spec_check 2>&1 | grep -E "test result|FAILED|panicked"
  ```
  - Expected: `test result: ok`, with the four new specialiser tests among the passes.
  - The pre-existing specialiser tests must pass unchanged. The ones at risk are `every_corpus_term_specialises_to_something_the_checker_accepts_and_that_evaluates_the_same` and `a_divergent_term_stops_at_the_step_limit`. A failure there is a walk bug, not a pin to move: stop and report.
  - The mutation test `every_mutated_certificate_is_rejected_unless_it_really_replays_to_its_claim` must pass too, with its Dist-count assertions. Any failure: stop and report.
  - Run `bash scripts/check/size_check.sh` and `bash scripts/check/test_placement_check.sh`. Expected: both pass, and `specialise.rs` and `specialise/tests.rs` are each under 1000 lines.

- [ ] **Step 5: The planted bug, made, seen to fail and undone (spec Testing 5).**
  - In `distribute`, before the head's own step for the first argument, push `Step::Dist { redex: s.app(t_arm, args[0]) }`, where `t_arm` is the head's then-arm when it is an `If`, and leave `cur` unchanged.
  - Run:
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && cargo test -p tatic -j 4 --lib if_headed_calls_distribute 2>&1 | grep -E "panicked|checker rejected|test result"
  ```
  - Expected: `if_headed_calls_distribute_to_their_hand_built_forms` FAILS with "the checker rejected the specialiser's own trace" on the nested row.
  - Then undo that one edit by hand with the Edit tool (the file holds the task's uncommitted work, so no `git checkout`), and rerun the same test to see it pass again.
  - Record the failure line for Task 6's finding.

- [ ] **Step 6: Run the lib suite and the fuzz test through the wrapper, and see the expected failures.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist" && powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name dist-suite-pins -Affinity CFF -Command 'cargo test -p tatic -j 4 --lib 2>&1 && cargo test -p tatic -j 4 --test compile_fuzz specialisation_is_checked -- --nocapture 2>&1 && cargo test -p tatic -j 4 --test golden_wat 2>&1'
  ```
  - If it will take more than 10 min, use `-Detach` and a watcher as in Task 1 Step 9.
  - Expected failures, and only these: `baseline_fixture_matches` (the three rows' `specialised`) and `census_gate_work` (lines 20, 22 and 37 of the golden).
  - Possibly also failing: `specialised_benchmark_terms_lower_to_their_golden_wat`, for a term whose trace now holds a `Dist`.
  - Any other failure: stop and report. That includes `verdicts_match`, any `gate_mutants` test and any `jit::tests` assertion on `stats.specialised`.

- [ ] **Step 7: Move the pins.**
  - Print the rows with `cargo test -p tatic -j 4 --lib print_baseline_rows -- --ignored --nocapture`. Copy only the three named rows into `BASELINE`. Expected: `specialised: 1` on each, with `installs: true, compiled: 1` unchanged.
  - Regenerate the golden with `UPDATE_GOLDEN=1 cargo test -p tatic -j 4 --lib census_gate_work`, then check `git diff --stat crates/tatic/tests/golden/gate_work_census.txt`. Expected: only lines 20, 22 and 37 change.
  - For a `_specialised.wat` that moved, check that the term's trace holds a `Dist` before regenerating with `UPDATE_GOLDEN=1 cargo test -p tatic -j 4 --test golden_wat`.
  - A row or line that moves without a `Dist` in its trace: stop and report.

- [ ] **Step 8: Rerun Step 6's command with `-Name dist-suite` and see it pass.**
  - Expected: every test passes.
  - The fuzz line reads `specialisation fuzz: N/1000 terms specialised, …, D with a distribute step` with `D > 0`.
  - Record the whole line for Task 6, since `docs/proven.md`'s counts move. HEAD's line is "645 … specialise, 564 compile (213 from h')".

- [ ] **Step 9: Commit.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && bash scripts/check/tour_check.sh && bash scripts/check/all.sh && git add crates/tatic/src/jit/specialise.rs crates/tatic/src/jit/specialise/tests.rs docs/TOUR.md crates/tatic/src/verify/spec_check/tests.rs crates/tatic/tests/compile_fuzz.rs crates/tatic/src/jit/compile/tests.rs crates/tatic/src/gate/tests/gate.rs crates/tatic/src/gate/tests/gate_mutants.rs crates/tatic/src/gate/tests/baseline.rs crates/tatic/tests/golden/gate_work_census.txt && git diff --cached --stat && git commit -m "$(printf 'specialise: distribute an if-headed call'"'"'s arguments into the arms, one checked Dist step per if, in the one search loop; the pins: the mutation test retargets Dist steps, the fuzz test counts them, a fallback fixture past the tree cap, closure-carrying mutant subjects compiled unspecialised, three baseline rows and census work lines moved\n\n<attribution line>')"
  ```
  Add any regenerated `_specialised.wat` paths to the pathspec.

### Task 5: The acceptance runs

**Files:**
- Create: docs/runs/2026-12-11/scripts/dist_accept.py
- Modify: `docs/runs.md` (rows written by `run.ps1`; committed in Task 6)

**Interfaces:**
- Consumes:
  - the base runs `2026-12-11-dist-pipe-base` and `-base23` (Task 1)
  - `docs/runs/2026-12-10/scripts/r1_compare.py DIR_A DIR_B`
  - `docs/runs/2026-12-10/scripts/r1_cap.py DIR_A DIR_B`
- Produces: `dist_accept.py DIR_A DIR_B [MAX_RATIO]`. It exits 1 on a lost row, a costlier row, or a work ratio over `MAX_RATIO` among the rows whose work changed. `r1_compare.py`'s ratio covers every row accepted both ways, and the spec's 0.30 covers only the changed ones.

- [ ] **Step 1: Write docs/runs/2026-12-11/scripts/dist_accept.py.**
  ```python
  # dist_accept.py DIR_A DIR_B [MAX_RATIO]: the distribute step's acceptance over two census replays (replay.tsv of each
  # run folder, same row order): rows Accepted in A and not in B (lost), rows Accepted in both with more work in B
  # (costlier), and total gate work B/A over the rows Accepted in both whose work changed. Exits 1 on a lost or costlier
  # row, or a ratio over MAX_RATIO.
  import io, sys
  def rows(d):
      return [l.rstrip('\n').split('\t') for l in io.open(d + '/replay.tsv', encoding='utf-8') if l.strip()]
  a, b = rows(sys.argv[1]), rows(sys.argv[2])
  assert len(a) == len(b) and all(x[0] == y[0] for x, y in zip(a, b)), 'the replays are not of the same rows'
  lost = [x[0] for x, y in zip(a, b) if x[1] == 'Accepted' and y[1] != 'Accepted']
  both = [(int(x[3]), int(y[3]), x[0]) for x, y in zip(a, b) if x[1] == y[1] == 'Accepted']
  costlier = [h for wa, wb, h in both if wb > wa]
  changed = [(wa, wb) for wa, wb, _ in both if wb != wa]
  ratio = sum(wb for _, wb in changed) / max(1, sum(wa for wa, _ in changed))
  print('rows', len(a), 'lost', len(lost), 'costlier', len(costlier), 'changed', len(changed), 'work ratio over changed %.4f' % ratio)
  for h in lost + costlier:
      print('miss', h)
  over = len(sys.argv) > 3 and ratio > float(sys.argv[3])
  sys.exit(1 if lost or costlier or over else 0)
  ```

- [ ] **Step 2: Run the two "after" replays** on the commit of Task 4. Do it exactly as in Task 1 Step 9, one after the other, with each watcher armed:
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
  export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-dist"
  export TATIC_REPLAY_IN="$(cygpath -w "$PWD/docs/runs/2026-12-11/census-fr.tsv")"
  export TATIC_REPLAY_PIPELINE=1
  unset TATIC_REPLAY_BUDGET
  powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name dist-pipe-after -Affinity CFF -Detach -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && cargo test -p tatic -j 4 --lib census_replay -- --ignored --test-threads 1'
  # after it ends:
  export TATIC_REPLAY_BUDGET=8388608
  powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name dist-pipe-after23 -Affinity CFF -Detach -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && cargo test -p tatic -j 4 --lib census_replay -- --ignored --test-threads 1'
  ```
  Expected: exit 0, and 1806 lines in each `replay.tsv`. If the date has moved on, the run folders carry the new date; use the folders the launch lines print.

- [ ] **Step 3: Compare.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
  R="$LOCALAPPDATA/claude-runs/tatic"
  for p in "dist-pipe-base dist-pipe-after" "dist-pipe-base23 dist-pipe-after23"; do set -- $p
    python -P docs/runs/2026-12-10/scripts/r1_compare.py "$R/2026-12-11-$1" "$R/2026-12-11-$2" < /dev/null
  done
  python -P docs/runs/2026-12-11/scripts/dist_accept.py "$R/2026-12-11-dist-pipe-base" "$R/2026-12-11-dist-pipe-after" < /dev/null
  python -P docs/runs/2026-12-11/scripts/dist_accept.py "$R/2026-12-11-dist-pipe-base23" "$R/2026-12-11-dist-pipe-after23" 0.30 < /dev/null
  python -P docs/runs/2026-12-10/scripts/r1_cap.py "$R/2026-12-11-dist-pipe-base23" "$R/2026-12-11-dist-pipe-after23" < /dev/null
  ```
  Expected (the baseline is the pipeline on Task 1's commit, the "before" runs, per the spec):
  - `r1_compare.py`: `rows 1806` both times, and no `changes` key whose first verdict is `Accepted`. At 2^21, `('NotCovered', 'Accepted')` gains are allowed. The per-row line ends `more 0`.
  - `dist_accept.py` at 2^21: `lost 0 costlier 0`, exit 0.
  - `dist_accept.py` at 2^23: `lost 0 costlier 0` and `work ratio over changed` at or under `0.30` (y2: 0.264), exit 0. `changed` should be near y2's 1149 accepted both ways less its 85 unchanged.
  - `r1_cap.py` at 2^23: `under in B` at least 170 (y2: 178 of 182).
  - **On a miss, stop and report.** That is a lost row, a costlier row, a ratio over 0.30, fewer than 170 brought under the cap, or a row count other than 1806. Give the `miss` hashes and the full output, and do not tune anything. A lost row also triggers the third `PARKED.md` entry in Task 6.

- [ ] **Step 4: Commit the script.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && bash scripts/check/all.sh && git add docs/runs/2026-12-11/scripts/dist_accept.py && git diff --cached --stat && git commit -m "$(printf 'dist_accept.py: the distribute step'"'"'s acceptance check over two census replays\n\n<attribution line>')"
  ```

### Task 6: Docs and PARKED

**Files:**
- Modify: `crates/tatic/src/jit.rs` (lines 10 and 214-216)
- Modify: `crates/tatic/src/jit/compile.rs` (lines 469 and 485)
- Modify: `crates/tatic/src/jit/shape.rs` (lines 119-122)
- Modify: `README.md` (line 14)
- Modify: `docs/proven.md` (a new section after "A curried term is typable whenever its base is"; the fuzz counts near line 270)
- Modify: `PARKED.md`
- Create: docs/tier-cycle/15-the-jit-and-the-target-machine/46-the-distribute-step.md
- Modify: `docs/tier-cycle/README.md` (index line after 45's)
- Modify: `docs/runs.md` (the six rows: `dist-pipe-base`, `-base23`, `-after`, `-after23`, `dist-suite-pins`, `dist-suite`)
- Modify: the spec and this plan (front matter `status: done`)

**Interfaces:** none (docs only). Consumes the numbers from Task 1 Step 9, Task 4 Steps 5 and 8, and Task 5 Step 3.

- [ ] **Step 1: Find every two-rule wording.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && git grep -n -i -E "βv and η|βv/η|βv, and η|beta-v \(and|beta-v specialiser|βv-reduces known|one step that is not|trace of βv|OtherCall" -- ':!docs/runs*' ':!docs/superpowers/spikes' ':!docs/superpowers/specs' ':!docs/superpowers/plans' ':!docs/related-work' ':!docs/tier-cycle'
  ```
  - At HEAD the grep finds `README.md:14`, `jit.rs:10,215,216`, `jit/compile.rs:469,485`, `docs/TOUR.md:80,124,193` and `jit/shape.rs:122` (the TOUR ones are already reworded in Tasks 3 and 4).
  - It also finds sites that stay: `spec_check.rs:2` (already reworded in Task 3), `fuzz_gen.rs:428` (true as it stands), `gate/reach.rs:370`, `jit/compile.rs:297`, `PARKED.md:843,860` and `jit/shape.rs:145,147,252`.
  - Every hit must end up in the list below, or be named in the commit message as left unchanged, with why.
  - `docs/related-work/` and `docs/tier-cycle/` are history and stay.
  - `samples.rs:54,66` ("βv-reduces") describe terms that only βv-reduce and stay.

- [ ] **Step 2: Make the wording changes.**
  - `jit.rs:10`: "by checked βv and η traces" becomes "by checked traces (βv, distribute and η steps)".
  - `jit.rs:215-216`: "βv/η-equivalent" becomes "equivalent by checked steps". "βv and η steps preserve types (`docs/proven.md`, "A curried term is typable whenever its base is")" becomes "βv, distribute and η steps preserve types (`docs/proven.md`, "A curried term is typable whenever its base is" and "A distributed term is typable whenever its source is")".
  - `jit/compile.rs:469`: "by checked βv and η traces" becomes "by checked traces (βv, distribute, η)".
  - `jit/compile.rs:485`: "(βv, and η for a curry's expansions)" becomes "(βv and distribute steps, and η for a curry's expansions)".
  - `jit/shape.rs:119-122`: after "outside every fragment.", add: "The specialiser distributes an `If`-headed call's arguments into its arms (`verify/spec_check.rs`, `Step::Dist`), so such a call reaches a reader only when no checked specialisation removed it (a limit cut the trace, or the specialised term declined and the source compiled)."
  - `README.md:14`: "it first βv-reduces known closures" becomes "it first βv-reduces known closures and distributes a call headed by an `if` into its arms".
  - `docs/proven.md`:
    - After the curried section, add `### A distributed term is typable whenever its source is`, with the spec's typing paragraph in its own words. Include the converse ("not needed"), and name `jit/specialise/tests.rs#distributed_forms_are_typed_whenever_their_sources_are` as its pin.
    - In the fuzz paragraph, replace "645 of the 1000 seeds specialise, 564 compile (213 from `h'`), and 4400 compiled runs are compared" with the line recorded in Task 4 Step 8, adding "D hold a distribute step".
    - Add the planted bug of Task 4 Step 5 to the "Verified test teeth" sentence.

- [ ] **Step 3: Write the finding** docs/tier-cycle/15-the-jit-and-the-target-machine/46-the-distribute-step.md.
  - Heading: `### The distribute step (2026-12-11)`.
  - In order, it holds:
    - the question;
    - the census numbers moved from `PARKED.md`'s "Calls headed by an `if`" (x1's 788/760/715, u2's survey, v1's decision, y2's untrusted measurement);
    - the step as built (the commits of Tasks 3 and 4);
    - the planted bug;
    - the acceptance runs (the four run names, Task 5's printed lines, the 0.30 and 170 bars against what was met);
    - the fuzz line.
  - Index it in `docs/tier-cycle/README.md`, after 45's line: `- [15-the-jit-and-the-target-machine/46-the-distribute-step.md](15-the-jit-and-the-target-machine/46-the-distribute-step.md): The distribute step (2026-12-11)`.

- [ ] **Step 4: Update `PARKED.md`.**
  - Delete the entry "**Calls headed by an `if`**" (line 860 to the line before "**The checker's `Step` as a bare redex hash**").
  - In the folding entry (line 846), replace "the distribute step of "Calls headed by an `if`"" with "the distribute step (`docs/tier-cycle/`, "The distribute step (2026-12-11)")". Check the exact title form that `scripts/check/cite_check.sh` resolves.
  - In "Curry declines a base its replay cannot reach", add one clause citing the same finding for how many census terms reach the curry after the step. Take the count from `r1_compare.py`'s 2^23 output, or say "not counted".
  - Add two entries, each with what, why parked, trigger, evidence and status, near the folding entry:
    - **A duplication policy for the distribute step.** What: a term the tree cap declines only after distribution (the fixture of `a_checked_specialisation_that_does_not_compile_falls_back_to_h`). Why parked: not seen in the census (Task 5). Trigger: a census or held-out term that installs its source only because its distributed form is over `MAX_TREE_NODES`. Status: parked.
    - **`reducible` seeing through `if` arms.** What: `(\x. if c (\y. A) (\y. B)) v a`, with a capturing `v` used in `A`, is not inlined. Why parked: by decision (spec, "Docs"). Trigger: a census term that keeps such a closure. Status: parked.
    - Only if Task 5 lost a term, a third entry: retrying the source when the specialised term fails the gate (`jit.rs#prove_install`), with the lost hashes as evidence.

- [ ] **Step 5: Set the front matter.** The spec and this plan get `status: done`. If anything departed from the plan, add a short "Executed … with these departures" note under this plan's front matter, as `2026-12-08-staged-class-table.md` does.

- [ ] **Step 6: Run the guards and commit.**
  ```bash
  cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" && bash scripts/check/all.sh && git add crates/tatic/src/jit.rs crates/tatic/src/jit/compile.rs crates/tatic/src/jit/shape.rs README.md docs/proven.md PARKED.md docs/tier-cycle/15-the-jit-and-the-target-machine/46-the-distribute-step.md docs/tier-cycle/README.md docs/runs.md docs/superpowers/specs/2026-12-11-distribute-step-design.md docs/superpowers/plans/2026-12-11-distribute-step.md && git diff --cached --stat && git commit -m "$(printf 'The distribute step'"'"'s docs: three rules where two were named, the typing claim in proven.md, finding 46 with the acceptance runs, PARKED'"'"'s if-headed-call entry moved there and two entries added; run rows\n\n<attribution line>')"
  ```
