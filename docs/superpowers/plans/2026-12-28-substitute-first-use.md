---
status: active
---

# Substitute a first-used operator argument, delete the table step: Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** milestone v0.18 of `ROADMAP.md`, decided 2026-12-28 as "substitute single-use, delete the step": the
specialiser writes an operator argument in place of the parameter that binds it, where the checker can show the
answers are the same in every context, and the class table step of v0.17 and everything only it uses are deleted.

**Architecture:** one rule of the checker changes and one kind goes. `Kind::BetaV`'s redex becomes a spine,
`App^m(Abs^m b, a1 .. am)` with `m >= 1`, and an argument is a value, as today, or an operator tree that ends and
fails only by `TypeError` whose parameter `b` evaluates first on every path. The specialiser substitutes such an
argument when its parameter is used once. `Kind::Table`, `Laws`, the law gate, the proposer and church-bv's
`class_laws` are deleted, and tatic no longer depends on church-bv.

**Spec:** the Design section of this file (one rule and its reason; no separate spec).

## Design

**What was measured.** Throwaway spikes on `e8b6b973`, each reverted:

- *The plain widening* (`docs/runs/2026-12-28/patches/v18_substitute_spike.patch`, runs `2026-12-28-m1-spike`,
  `2026-12-28-m1-spike-suite2`): `beta_v` accepts any operator tree with no `div` or `mod` as an argument. Unsound on
  an untyped term: `crates/tatic/tests/compile_fuzz.rs#specialisation_is_checked_and_preserves_meaning_on_random_terms`
  fails at seed 450 (`Ok(21)` against `Err(TypeError)`): a tree can hold a variable bound to a closure, and dropping
  the tree, or moving it into an untaken arm, drops its `TypeError`. It would need the table step's typing premise.
- *The first-use rule* (`docs/runs/2026-12-28/patches/v18_first_use_spike.patch`, runs `2026-12-28-m1-spike-c`,
  `2026-12-28-m1-spike-c-suite`, rows `docs/runs/2026-12-28/v18_first_use_spike.tsv`): all 7 tests of
  `compile_fuzz.rs` pass. Of the 1,075 compositions of the 25 Hacker's Delight routines 275 change, every one
  smaller: 4,247 to 3,347 module instructions (21%), 550 to 275 functions; all 275 install on the gate's `Accepted`
  and answer as `eval` does on the 512 edge tuples. Three rows of `crates/tatic/tests/golden/gate_work_census.txt`
  move (build work 84,758 to 40,028, check work 25,303 to 18,010) and one golden `.wat`. The spike took a spine step
  only where an argument was an operator; a value-only spine kept its per-argument steps. Without the spike's clause
  for an applied lambda's body the counts are the same (run `2026-12-28-m1-spike-c-noclause`), so the rule below
  leaves that clause out.

**The rule.** A *tree* is a variable, a literal, or a total operator (every operator but `div` and `mod`) on two
trees. In a closed source every variable is bound, so a tree ends, has no effect, and fails only by `TypeError` (an
operand holding a closure or a `rec`). A term is *safe* when it is a value or a tree. A spine
`App^m(Abs^m b, a1 .. am)` contracts to `b` with every `ai` substituted when each `ai` is a value, or is a tree whose
parameter is *reached first* in `b`: evaluating `b` evaluates that parameter on every path, and only safe terms
before it. Reached first, for a variable in `t`:

- `t` is that variable;
- `t` is an operator on `l` and `r`: reached first in `l`, or `l` is safe and it is reached first in `r`;
- `t` is `if c ..`: reached first in `c` (never by an arm);
- `t` is `f a`: reached first in `f`, or `f` is safe and it is reached first in `a`;
- otherwise not (no case goes under a binder, so the variable's index never shifts).

**Why it holds in every context.** Before the step `eval` runs `a1 .. am` in order, then `b`; after it, each tree
argument runs where its parameter stood. Every term whose evaluation moves relative to another (the tree arguments,
the safe terms of `b` before each first use) ends and can fail only by `TypeError`: if one fails, both forms answer
`TypeError`; if none does, each tree has the same value in both forms (environments are immutable), the first use is
reached, and the rest of `b` runs the same; a later use evaluates the tree again to the same value. `eval` checks an
operator's operand types after both operands, an `if`'s after its condition, and a call's head after its argument,
which is the order the cases assume. No typing premise is needed, so with the table step gone every kind of the
checker holds in every context. Not accepted, though the plain widening took them: a parameter unused, first used
in an arm or under a lambda, or after a call or a `div`. None of the 275 compositions needs one.

**The policy** (untrusted): substitute a tree argument only when its parameter is used exactly once, not under an
unapplied lambda (`occurrences`), and reached first. A parameter used twice keeps its `let` (finding 51: the
substituted form is larger on 734 of 800 such compositions).

**Decisions taken here, for the owner to overturn:**

1. The first-use rule, inside `BetaV` (same name), in place of a typed-only widening or a second kind.
2. One step per spine for every spine, value-only ones included: one path in the specialiser, shorter traces. Not
   measured by the spike. Task 4 step 4 measures it; if a golden moves that the spike did not move, the executor
   falls back to the spike's shape (a spine step only where a tree argument is present) and parks the rest.
3. An operator's totality is a field of its row, held to the row's value function by a test, not a name list.

## End-state fit

| Change | Where it lives | Replaces | Deletes |
|---|---|---|---|
| Spine β with the first-use rule | `crates/tatic/src/verify/spec_check.rs` (`beta_v`, two private predicates) | `beta_v` on one argument | `table`, `Kind::Table`, `TableArgs`, `Laws`, the `laws` parameter of `check` |
| One step per spine, tree arguments | `crates/tatic/src/jit/specialise.rs` (`specialise`, `reducible`, its own two predicates) | the per-argument loop and its retargeting of later arguments | `Law`, `shrinking_laws`, `instance`, `find_table`, `table_contract`, the `laws` parameter of `specialise` and `replay` |
| Totality of a row | `crates/tatic-wasm/src/ops.rs` (`Dom.total`), read by `PrimOp::total` in `crates/tatic/src/lang/term.rs` | the law gate's `def_eq` against `dom_true` | |
| No laws in the engine | `crates/tatic/src/jit.rs`, `crates/tatic/src/jit/compile.rs` | `JitEngine::with_laws`, `laws()`, the field, the parameters | about 130 `Laws::default()` arguments (lib tests, `tests/compile_fuzz.rs`, `tests/golden_wat.rs`) |
| The law gate, proposer, class laws | gone | | `crates/tatic/src/gate/law.rs`, `crates/tatic/src/gate/law/tests.rs`, `crates/tatic/src/testing/law_proposer.rs`, `crates/tatic/src/jit/table_step_tests.rs`, `crates/church-bv/src/class_laws.rs`, `scripts/check/law_adder_check.sh` and its test, tatic's `church-bv` dev-dependency (and its `Cargo.lock` line), `test_corpus.rs#laws_of`; in `crates/tatic/src/testing/hd_corpus.rs` `prefix_over`, its test, `Reader.lenient` and the `whole()` split |
| church-bv as before v0.17 | `crates/church-bv/src/job.rs`, `rewrite/term.rs`, `rewrite/plan.rs`, `classes.rs` | | `Setup::empty`, `keep_proofs` (`proofs` under `cfg(test)` again), `OpInfo::shift` back to `bool`, `Term::closed`, `pub goods`, `Term::interp` and `interp_in` back under `cfg(test)` |
| The measurement | one `#[ignore]`d test in `crates/tatic/src/jit/hd_corpus_tests.rs` | `the_hd_routines_with_and_without_the_table_step` | that test |

Kept from v0.17: the kernel's saturating tree count, `hd_corpus.rs#routines`,
`the_hd_routines_install_and_agree_with_eval`, every finding and run row, the table step's spec and plan.

**Guard.** The deletion removes a feature, not a class of drift, so it leaves no shrinking allowlist; Task 2's test
is the standing check that the totality field and the row agree.

## Global Constraints

- Work in `C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f` (branch `dec-fast`), from
  `e8b6b973` or later. Before the first build: C: has at least 5 GB free, no orphan `cargo`, `rustc` or `python` of
  ours, no live exclusive CPU lease.
- Every cargo run goes through the wrapper, from bash, written `run <kind> <name> '<cargo args>'`:
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind <kind> -Name <name> -Affinity CFF -Command 'set "CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-v17" && cargo <cargo args>'`
  with `-j 6`. A step passes only when `out.log` has `test <full name> ... ok` for each test it names. One cargo at
  a time; no source edit while one runs.
- **The suites**, at the end of tasks 1, 4 and 6: `run gate v18-<task>-suites 'test -p tatic -p tatic-wasm -p church-bv -j 6 --no-fail-fast'`.
- Each task ends with `bash scripts/check/all.sh` (`all: ok`), `bash scripts/check/tour_check.sh` when it edits
  `docs/TOUR.md`, then one commit (explicit pathspecs; the wrapper's `docs/runs.md` rows and `Cargo.lock` included).
- Endings: `git ls-files --eol <file>` before editing; keep them. Edit tool only; never `sed -i`, never `cargo fmt`;
  python never reads stdin.
- `spec_check.rs` uses only `crate::lang::term` and `std` (a test enforces it) and shares no predicate with
  `specialise.rs`: each has its own "tree" and "reached first", as each has its own substitution.
- `size_check.sh` and `test_placement_check.sh` before a commit that adds to `crates/tatic/src/jit/tests.rs` (983
  lines), `gate/tests/gate.rs` (948) or `jit/compile/tests.rs` (944).
- No push, tag or version bump.

## Review Focus

Closed terms; a closure reaches a variable by an enclosing application, not through `apply_term`. Each is a row of
Task 3's table.

1. First use inside an arm, `(lam (x) ((lam (t) (if x t 0)) (add x 1)))`: refused; the specialiser keeps the `let`
   and the term installs.
2. Unused, a closure under the operator, `((lam (f) ((lam (t) 0) (add f 1))) (lam (y) y))`: refused; `eval` answers
   `TypeError`.
3. An argument holding `div`, `(lam (x y) ((lam (t) (add t 1)) (div x y)))`: refused.
4. Fewer arguments than binders, `(lam (x) ((lam (t u) (add t u)) (add x 1)))`: refused.
5. After a call, `(lam (x) ((lam (g) ((lam (t) (add (g x) t)) (add x 1))) (lam (y) y)))`: refused; after a safe
   operand, `(lam (x y) ((lam (t) (add (and x y) t)) (add x 1)))`: accepted.

---

### Task 1: Delete the table step

**Produces:** `spec_check::check(store, h, trace, claimed)`; `specialise::specialise(store, h)`;
`specialise::replay(store, h, trace)`; `compile::compile_specialised(store, h, n)`,
`compile_specialised_why(store, h, n)`; `JitEngine::new()` only.

- [ ] **Step 1:** census: `grep -rn "Laws\b\|Kind::Table\|TableArgs\|prove_law\|law_proposer\|class_laws\|add_checked_law\|laws_of\|with_laws\|keep_proofs\|Setup::empty\|\.closed()\|prefix_over\|lenient\|interp" crates --include=*.rs`,
  minus church-bv's own `miner/laws.rs` family. Save it in the run folder; every line is deleted, rewritten, or
  named in the commit message as kept, with its other user. Save `cargo test ... -- --list` output too.
- [ ] **Step 2:** delete the files and items of End-state fit, then fix each caller the compiler reports. A test
  whose subject is the step or a law goes (the `laws_of` callers in `spec_check/tests.rs` and
  `specialise/tests.rs`, the table tests of `jit/tests.rs`, `compile/tests.rs`, `compile/applied_tests.rs`,
  `gate/tests/baseline.rs`, the mutation test's table arm,
  `hd_corpus_tests.rs#the_hd_routines_with_and_without_the_table_step`). `hd_routines` moves from `law_proposer.rs` to
  `crates/tatic/src/testing/hd_corpus.rs` (Task 5 uses it). church-bv: revert each v0.17 addition of the table
  (`git diff v0.16.0..v0.17.0 -- crates/church-bv` is the list).
- [ ] **Step 3:** `run gate v18-t1-build 'test -p tatic -p tatic-wasm -p church-bv -j 6 --no-run'`: no unused-item
  warning. The suites: every binary `ok`; the tests missing from `-- --list` are exactly those deleted in step 2
  (names in the commit message).
- [ ] **Step 4:** text that would now lie or cite a deleted path (`perl scripts/check/path_cite_check.pl .` lists the
  cites): the headers of `spec_check.rs` and `specialise.rs`, comments of `compile.rs` and `jit.rs` (the cite of the
  deleted `docs/proven.md` section included); `README.md`; `CLAUDE.md` (the `law_adder_check.sh` bullet);
  `docs/TOUR.md`; `docs/proven.md` (the table step in "What's actually proven", the section "A table-stepped term is
  typable whenever its source is" and the cite of it); `docs/learned-vs-fixed.md` (the class-table row's clause on
  the JIT: deleted in v0.18); findings 49 and 50 and `PARKED.md` ("(deleted in v0.18)" beside each cited path;
  `PARKED.md`'s entries are rewritten in Task 6). Guards, commit.

### Task 2: A row says whether its operator is total

**Files:** `crates/tatic-wasm/src/ops.rs`, `crates/tatic/src/lang/term.rs`; test `crates/tatic/src/jit/op_table_tests.rs`.

**Produces:** `Dom { circuit, total: bool }` (`Dom::TOTAL` true; `NONZERO_SECOND`, `DIV` false);
`PrimOp::total(self) -> bool`.

- [ ] **Step 1:** failing test `a_total_row_has_a_value_everywhere`: for every `Class::Word` row, `dom.total` is true
  exactly when the row's `value` at 64 bits is `Some` on every pair of `ir_fuzz::EDGES` (8 words, with the least
  integer, -1 and 0) with 64 and 65 added; `div` and `mod` are asserted false by name. (The file's `agree` already holds the domain circuit to `value`.)
- [ ] **Step 2:** FAIL (no field). Add the field (the hand-built `Dom` of `op_table_tests.rs` gets `total: false`)
  and `PrimOp::total`. PASS. Guards, commit.

### Task 3: The checker's rule

**Files:** `crates/tatic/src/verify/spec_check.rs`; test `crates/tatic/src/verify/spec_check/tests.rs`.

**Produces:** `Kind::BetaV` whose redex is a spine of `m >= 1` arguments; reasons `"redex is not an application"`,
`"redex head is not a lambda"` (fewer leading binders than arguments), `"redex argument is not a value"` (neither a
value nor a tree reached first).

- [ ] **Step 1:** failing test, one table `spine_steps`. Accepted: a one-argument value redex; a two-argument value
  spine in one step; `(lam (x y) ((lam (t) (add t 1)) (add x y)))`; a tree argument between two value arguments;
  first use in an `if` condition; a parameter used twice, first use reached; Review Focus 5's second term; a head
  that is a lambda holding the parameter, `(lam (x) ((lam (t) ((lam (y) t) t)) (add x 1)))`; a head that is a tree,
  `(lam (x) ((lam (t) ((add x 2) t)) (add x 1)))` (`NotAFunction` comes after the argument). Refused, each with
  `"redex argument is not a value"`: Review Focus 1 to 5, an argument that is an `if`, one that is a call. Every accepted row
  asserts `eval` of the source and of the claimed term agree, with a closure bound where a variable sits under an
  operator.
- [ ] **Step 2:** FAIL. Implement: unwind the spine with this file's own loop, peel `m` binders, test each argument
  (`is_value`, or `tree` and `reached_first(b, m - 1 - i)`), contract by `beta` outermost first; both predicates
  memoised (a term is a DAG). PASS.
- [ ] **Step 3:** the header: the βv paragraph states the rule and its reason (this is their one home; the finding
  and the docs link here), and says every kind holds in every context. `docs/TOUR.md` gains its glossary lines (spine step, tree, reached
  first) in this commit. Guards, commit.

### Task 4: The specialiser

**Files:** `crates/tatic/src/jit/specialise.rs`; tests `crates/tatic/src/jit/specialise/tests.rs`,
`crates/tatic/src/verify/spec_check/tests.rs`, `crates/tatic/tests/compile_fuzz.rs`, `crates/tatic/tests/golden_wat.rs`,
`crates/tatic/src/gate/tests/{modules,loop_form,baseline}.rs`, `crates/tatic/src/testing/test_corpus.rs`, the goldens.

- [ ] **Step 1:** failing test `a_first_used_operator_argument_is_substituted`: three terms through `JitEngine`
  (used once and reached first: one function; used twice: two; Review Focus 1: two), each installed, equal to
  `eval` on edge words, its trace accepted by `check`.
- [ ] **Step 2:** `reducible`: a `Prim` argument passes when this file's `tree` holds, `occurrences` is `(1, false)`
  and this file's `reached_first` holds. `specialise`: one `Kind::BetaV` step per reducible spine (redex
  `App^k(head, args[..k])`, contraction `instantiate` folded over the arguments); the per-argument loop goes.
  `replay` substitutes a spine's arguments mechanically (no predicate: it confirms a claim, it does not judge).
  Step 1 PASSES.
- [ ] **Step 3:** the mutation test gains spine mutants (an argument dropped, two swapped, a tree replaced by one
  holding `div`): each refused, or confirmed by `replay`. The fuzz
  (`specialisation_is_checked_and_preserves_meaning_on_random_terms`) counts steps whose spine holds a non-value
  argument and asserts a floor read off the first run; if the generator yields none, `gen_redex_rich` learns to
  bind an operator argument used once.
- [ ] **Step 4:** decision 2's measurement. Reread every pinned `trace.len()` and kind string of
  `specialise/tests.rs` and update each with its reason. `UPDATE_GOLDEN=1` for `gate_work_census.txt` and the `.wat`
  files, read the diff. Expected, from the spike: the census rows `twice_inc_n`,
  `tail_recursive_loop_with_if_between_closures_self_call_arg`,
  `tail_recursive_loop_with_pap_producing_root_self_call_arg`, and that last term's `_specialised.wat`. Any other
  moved golden: fall back per decision 2 and record it.
- [ ] **Step 5:** five lib tests the spike broke need a module with a callee
  (`gate::tests::modules::{a_padding_slot_read_is_rejected, case_13_controls_are_rejected, goal_2_targets_are_accepted, call_site_mutants_are_rejected}`,
  `gate::tests::loop_form::setbr_mutants_are_rejected`), and so do the two `a_local_get_*` tests of `modules.rs`
  that share the padding fixture. `twice_inc_n` (`test_corpus.rs`), `tail_pap` (`crates/tatic/src/support/samples.rs`)
  and the padding test's `(lam (a b) (let (x (add a b)) (add x 1)))` no longer give one. Do not change a shared
  fixture (`twice_inc_n` is pinned in `baseline.rs` and `gate.rs` too): add a sibling of each whose bound parameter
  is used twice (`(add y y)` for `(add y 1)`, `(add x x)` for `(add x 1)`, a callee body `(and q q)` for
  `tail_pap`), repoint the tests and their `name ==` branches at it, and let the pins on the old terms take their
  new values. First confirm each sibling compiles to the callee shape its test hard-codes (`setbr`'s mutants expect
  `[konst 0, get 0, Call(0)]` and 54 mutants); one that does not is reported, and no assertion is weakened.
- [ ] **Step 6:** the suites. Guards, commit.

### Task 5: Measure and record

- [ ] **Step 1:** `the_compositions_with_a_first_used_argument_substituted` (`#[ignore]`, in
  `crates/tatic/src/jit/hd_corpus_tests.rs`): all 1,075 compositions, functions and instructions each, the
  spike's probe without its off arm; every composition is installed and compared with `eval`. Expected: 275 with
  one function, 3,347 instructions on them, 16,961 in all, none refused (the before counts, 4,247 and 17,861, are
  the spike's rows). Run through the wrapper; rows to `docs/runs/<date>/`.
- [ ] **Step 2:** the finding (a new section under `docs/tier-cycle/15-the-jit-and-the-target-machine/`, indexed):
  what was deleted and why (findings 49 to 51 by title), the unsound widening and its seed, the counts of step 1 and
  of the goldens, what the rule leaves (an arm, unused, after a call; a `let` as a frame slot, which the gate refuses
  as it stands: run `2026-12-28-n1-held-local`), what was not measured (time, machine code). The rule itself is
  cited from `spec_check.rs`'s header. A Sonnet fact-check against the rows before the commit.

### Task 6: Docs, parked work, close

- [ ] **Step 1:** `docs/proven.md`: "A term with an operator argument substituted is typable whenever its source
  is" (a tree is an `Int` and so is its parameter where an operator or the answer uses it); `docs/TOUR.md`: the
  specialiser's stage in the data flow.
- [ ] **Step 2:** `PARKED.md`: "A shared laws crate, and the table step outside tests" becomes `decided against`
  (findings 50, 51, Task 5); "Two other shapes of the shift bridge" likewise (its subject is deleted); the `lt`-sort
  entry, "Compile hot transformations" and "A step budget that literal-dense terms outgrow" lose their table-step
  wording; two new entries with triggers: substituting where the first-use rule refuses (needs a typing premise;
  trigger: a workload that counts such sites) and a `let` as a frame slot (trigger: a workload of operator arguments
  used more than once).
- [ ] **Step 3:** `ROADMAP.md`: `- v0.18 **Step goes, first uses substituted** - ...` with its Done-when (the step
  deleted, the 275 compositions each one function, the finding recorded); the Goals paragraph's sentence on v0.17
  and v0.18 brought up to date.
- [ ] **Step 4:** the suites; `bash scripts/check/all.sh --tests`; one whole-branch review (Opus) with Review Focus
  and the decisions; fixes test first; `status: done`; guards, commit. Delete
  `%LOCALAPPDATA%\cargo-targets\tatic-v17` once the branch is merged.
