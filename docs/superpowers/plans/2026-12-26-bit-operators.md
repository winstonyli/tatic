---
status: active
---

# Bit operators: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: superpowers:executing-plans (the tasks share interfaces and run in
> order). Steps use checkbox (`- [ ]`) syntax. A step marked **STOP** ends the run until the user chooses.

**Goal:** milestone v0.16 of `ROADMAP.md`: a comparison answers a word and `if` tests a word (stage A); an operator is
a table row, with rows `and` and `xor`, one swap mutant per operator, and the 25 routines of
`docs/corpora/hd-own/cases.txt` installed from source text (stage B).

**Architecture:** the spec's design. Stage A is the spike patch
`docs/runs/2026-12-26/patches/cmp_value_general.patch` applied (`git apply --check` passes on HEAD, with and without
its `statement.rs` hunk), less its spike scaffolding and its `call_dyn` hunk, plus the deletions the spec names and
the patch left.

**Spec (binding):** `docs/superpowers/specs/2026-12-26-bit-operators-design.md`. This plan adds no design beyond the
lines marked "Ruling". Measurements: `docs/runs/2026-12-26/cmp_value_spikes.txt`.

## Global Constraints

- Prelude: `cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"` (branch `dec-fast`). Before the
  first build: `(Get-PSDrive C).Free/1GB` at least 5, no orphan `cargo`, `rustc` or `python` of ours, no live
  exclusive lease in `%LOCALAPPDATA%\cpu-leases`. Cargo uses this plan's own
  `CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-bitops` and `-j 6`; the other dirs there are not ours.
- Every cargo run goes through `run.ps1` (RUNS.md): `-Kind <kind> -Name bitops-t<task>s<step>[-r<n>] -Affinity CFF
  -Command 'set "CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-bitops" && <cargo ...>'`, not timed. Per step:
  `cargo test -p <crate> -j 6 --lib -- <names>` (`-Kind probe`); a step passes only when `out.log` has
  `test <full name> ... ok` for every test the step names (a filter that matches nothing also exits 0). **The
  suites**, at named points only (`-Kind gate`): `cargo test -p tatic -p tatic-wasm -p church-bv -j 6`. **The table
  tests** (`-Kind bench`): `cargo test -p tatic -j 6 --lib op_table_agrees -- --ignored`. A golden is recorded by the
  same command with `set "UPDATE_GOLDEN=1" &&` in front. A run over a few minutes is `-Detach` with a watcher.
- Edit with the Edit tool, keeping each file's endings (`git ls-files --eol`, column `w/`: most `crates/` `.rs`,
  `PARKED.md`, `docs/syntax.md`, `docs/proven.md`, `cases.txt` are CRLF; `gate_mutants.rs`, `testing.rs`, the
  goldens, `docs/TOUR.md`, the spec and this plan are LF). Never `cargo fmt`. Python never reads stdin.
- Docs change in the commit that makes them false, after one Sonnet fact-check of the changed lines against the code,
  and `bash scripts/check/tour_check.sh` when `docs/TOUR.md` changed.
- Before each commit: `bash scripts/check/all.sh` prints `all: ok`; `git add <explicit paths>` and `docs/runs.md` (the
  wrapper's rows); `git diff --cached --stat`; the message ends with the session's attribution line. Never push, tag
  or bump. A task starts from a clean tree; on a STOP the tree is left uncommitted.
- Size: a tracked `.rs` file stays at or under 1000 lines (`jit/tests.rs` is 983: add nothing to it). `jit/shape.rs`
  has 259 inline test lines of 299: add no test there.
- A STOP is reported with the failing output in full and the numbers the spec's rule needs. A failure no step names
  is a STOP too. Nothing is re-pinned, raised or restated to get past one.

## Review Focus

1. `(if x a b)` with x a word that is not 0 or 1 (2^32, the least `i64`): wasm, `eval` and the source reading all
   take the first arm. Task 1, `any_word_is_a_condition_and_a_comparison_is_a_value`.
2. A comparison's 0/1 word in arithmetic at 64 bits (`(sub 0 (lt x y))` is 0 or -1). Same test; Task 6 for `lt_u`.
3. A binder named like a newly reserved word (`or and xor shl shr_u lt_u`) becomes a parse error. Task 4,
   `the_new_operator_names_are_reserved`; none exists in `crates/`, `docs/*.md` or `README.md` today.
4. Shift counts of 64 and more: the rows mask the count, and the present edges give counts 0, 1 and 63 (from -1 and
   the largest word); `op_table_agrees_at_n8_exhaustive` covers every count. No new edge is added.
5. The corpus translation's `lt` to `lt_u`, `shr1` to `shr_u` and `shl1` to `shl`: the routines' test compares
   `jit.apply` with `eval` on the same translated text and cannot see a wrong translation. Task 6's reader tests pin
   the text.

## End-state fit

The spec's "End-state fit" table, plus these.

- Ruling: with one kind left, the machine's stack is its depth (`usize`) where it was a list of kinds (Task 2).
- Ruling: in-crate test code names an operator by `crate::testing::op("add")` (`PrimOp::named(name).expect(name)`, in
  `crates/tatic/src/testing.rs`); `crates/tatic/tests/` and `testing/fuzz_gen.rs` (compiled into `tests/compile_fuzz.rs`
  too) spell `PrimOp::named("add").unwrap()`.
- Ruling: the generic swap carrier is built with the handle (Task 4), ahead of the routines' test; the old test's
  asserted lists cannot stay true across the handle and the new rows without a stopgap list.
- Ruling: the three copies of the big-stack thread helper (`gate/tests/gate.rs#big`, `on_big_thread` in
  `jit/memory_cap_tests.rs` and `jit/stack_tests.rs`) become one `crate::testing::on_big_thread` in Task 6, before a
  fourth user; `big` stays as a `pub(super) use` of it.

---

## Stage A

### Task 1: A comparison answers a word

**Files:** every file of the patch but `crates/tatic-wasm/src/machine/statement.rs`; `crates/tatic/src/jit/lower_wat.rs`;
`crates/tatic/src/jit/compile/tests.rs`; `crates/tatic/src/gate/tests/gate_reach.rs`; `PARKED.md`, `docs/TOUR.md`,
`docs/proven.md`; front matter of the spec and this plan (`status: active`).

**Interfaces (produced):** `tatic_wasm::encoding::gates::{nonzero, lt_s_word, le_s_word, eq_word}` (`fn(usize) ->
Expr`); `Node::If { cond: Box<Node>, then: Box<Node>, els: Box<Node> }`; `fn row_of(op: PrimOp, what: &str) -> Ins`.
Gone: `Class::Bit`, `K::B`, `Src::cond`, `is_comparison`, `Why::CmpValue`, `Why::Cond`.

- [ ] **Step 1: the failing tests,** each added where the patch has no hunk. In `jit/compile/tests.rs`, after
  `factorial_compiles_and_matches_interpreter`, `any_word_is_a_condition_and_a_comparison_is_a_value`:
  `(lam (x) (if x 10 20))` through `try_compile`, `instantiate` and `get_typed_func::<i64, i64>` at x in
  `[0, 1, -1, 1 << 32, i64::MIN]` answers `[20, 10, 10, 10, 10]`, each equal to `apply_term`;
  `(lam (x y) (sub 0 (lt x y)))` (`<(i64, i64), i64>`) over every pair of those five words equals `apply_term` and is
  0 or -1. At the end of `gate/tests/gate_reach.rs`, `what_was_declined_is_accepted`: for the literals
  `(lam (x) (add (lt x 1) 2))` and `(lam (x) (if x 1 2))`, `compiled(&|s| source(s, TEXT))` (import `compiled` from
  `super::gate`) and `gate_big(s, h, frag) == Verdict::Accepted`. Run both. Expected: both FAIL (`try_compile`
  declines).
- [ ] **Step 2: apply the patch.** `git apply --exclude='crates/tatic-wasm/src/machine/statement.rs'
  docs/runs/2026-12-26/patches/cmp_value_general.patch`, then `git add crates/tatic/tests/golden` (the spike's
  goldens, staged so that Step 5's diff is against them). `git diff --stat` shows no whole-file rewrite. The
  apply writes the LF files it touches as CRLF (`core.autocrlf`); the index is normalised, so leave them.
- [ ] **Step 3: finish what the patch left.**
  - `gate/tests/gate.rs`: delete the seven `spike_` rows with their comments and `spike_print_wat`; restore
    `assert!(r.0, "{name}: the proof does not check")`; the case the patch changed to `code[1..]` is labelled "the
    first instruction dropped", its comment without "the spike".
  - `jit/lower_wat.rs`: `row_of(op, what)` and its one caller, whose `what` no longer says "arithmetic"; drop the
    unused `Class` import.
  - `git rm` the goldens `rejects_a_comparison_used_as_a_value.wat` and `rejects_a_non_comparison_condition.wat`.
  - Comments the patch left false: in the files it touched and `machine/source.rs`, read every hit of
    `grep -nwiE 'bit|comparison|eleven'` and make each say what is now true (among them the `machine.rs` module doc
    and `Row` doc, the table's doc in `wasm.rs`, the docs in `op_table_tests.rs`, `toy_table.rs`, `gate_reach.rs`,
    `gate_mutants.rs`, `compile.rs`). `typed_family.rs#CMP_PERCENT`: comparisons are kept rare so that the pinned
    draws do not move; the number stays 2.
  - Check: `grep -rnE --include='*.rs' 'the spike:|SPIKE|"spike_|spike_\{|fn spike_' crates` and
    `grep -rn --include='*.rs' 'Class::Bit\|K::B\|is_comparison\|CmpValue\|Why::Cond\|Src::cond' crates` print
    nothing.
- [ ] **Step 4: the new tests and the gate.** `cargo test -p tatic-wasm -j 6 --lib`, then
  `cargo test -p tatic -j 6 --lib -- any_word_is_a_condition what_was_declined_is_accepted
  a_comparison_is_arithmetic op_table_agrees_at_n64_on_edges every_row_has_an_operator_swap_mutant gate_work`
  (`gate_work` selects `gate_work_by_shape` and `census_gate_work`, which fail on a moved golden line: that is Step 5;
  here read only whether each row's proof checks). Expected: PASS but for golden lines.
  The fallback of spec section 1: on a failure here, run `cargo test -p tatic -j 6 --lib gate::` once and list
  every failing test with its term (a moved golden line of the two work tests is not a failure here; a proof that
  does not check is). If each failing term's `.wat` has a `call_indirect`, apply the excluded hunk
  (`git apply --include='crates/tatic-wasm/src/machine/statement.rs' <patch>`), rerun, and ledger `Ruling: call_dyn
  edit taken` with the list. A failing term without one (the spike never gated `(if x 1 2)`), or a failure after the
  hunk: **STOP**.
- [ ] **Step 5: record the goldens against the spike's.** With `UPDATE_GOLDEN=1`: `cargo test -p tatic -j 6 --test
  golden_wat`, then `--lib gate_work`. Then `git diff -- crates/tatic/tests/golden` (work tree against the staged
  spike goldens). Expected with the `call_dyn` hunk: only the seven `spike_` lines removed. Without it: no `.wat`
  diff, and of the 61 work lines (40 census, 21 shape) none higher than the spike's in build or in check; list each
  line that differs with both pairs of numbers. A line higher, or any other diff: **STOP**.
- [ ] **Step 6: docs.** `PARKED.md`: delete "A comparison as a value is outside the compiled fragment" and "Guard Bit
  sites"; in "Fold total-row guards" add that the four comparisons are now guarded Word sites and what that cost
  (check up to 1.065 on one census row, medians 0.99 build and 1.01 check; the spikes file). `docs/TOUR.md` lines
  141, 143 and 183: no decline for a comparison as a value, no bit rows, the class list without `Bit`, no
  `is_comparison`. `docs/proven.md` 92-95: the two printed forms of the spec's "What is trusted".
- [ ] **Step 7: the suites and the table tests.** Expected: PASS but for the ignored typed family (red until Task 3).
  `tests/compile_fuzz.rs` (`INSTALLED` 300 of 300, `CAPPED` 0) and `tests/syntax_fuzz.rs` were never run by the spike:
  a pinned count that moves is a **STOP** with old and new values.
- [ ] **Step 8: commit.** "A comparison answers a word and `if` tests a word (v0.16 stage A)", saying whether the
  `call_dyn` edit was taken and how the work lines compare.

### Task 2: Delete `K`

**Files:** `crates/tatic-wasm/src/machine.rs`, `machine/prog.rs`, `machine/statement.rs` (its one `prog` call),
`machine/loop_tests.rs`; `crates/tatic/src/testing/ins_mutate.rs` (its `class.push()`); `docs/TOUR.md` line 39.

**Interfaces (produced):** `Class::push(self) -> bool`; `shape`'s stack, `out_stack(.., st: usize, ..) -> usize`,
`well_formed(.., st: usize, ..)`, `Machine::sty(&self, c, depth: usize, base)`, `code_ty(c)`,
`prog(.., depth: usize, ..)`, `seq`/`seq_step` with `st: usize`. `word(k)` goes for `v()`; failure strings print the
depth.

- [ ] **Step 1:** make the change. `grep -rnE '\bK::|: K\b|\[K\]|<K>' crates/tatic-wasm/src/machine.rs
  crates/tatic-wasm/src/machine crates/tatic/src/jit/op_table_tests.rs` prints nothing.
- [ ] **Step 2:** the suites and the table tests (the tests that assert `Layer::Shape` are in `tatic`). Expected:
  PASS as at Task 1 and `git status --short crates/tatic/tests/golden` empty. A golden that moves: **STOP**.
- [ ] **Step 3: commit.** "The machine's stack is a depth: `K` is deleted".

### Task 3: The typed family, recorded again

**Files:** `crates/tatic/tests/golden/typed_family.txt`.

- [ ] **Step 1:** `cargo test -p tatic -j 6 --lib the_typed_family_is_answered_as_pinned -- --ignored --nocapture`
  (`-Kind sweep`, detached, 5 to 8 min). Expected: FAIL on the golden only: no `Outside(CmpValue)` line, `Accepted`
  plus `NotCovered` is 1765 (1740 and the 25), `OwnName` 138, `ShortRec` 15, 1918 distinct. A panic of `outcome()`
  (`Rejected`, `Bug`), a new cause or another sum: **STOP**.
- [ ] **Step 2:** record with `UPDATE_GOLDEN=1`, read the diff, commit "The typed family with comparisons as values",
  with the old and new `Accepted` and `NotCovered`.

Stage A is done when Tasks 1 to 3 are committed with no open STOP.

---

## Stage B

### Task 4: `PrimOp` is a row handle, and every operator has one swap carrier

**Files:** `crates/tatic/src/lang/term.rs`, `lang/syntax.rs`, `lang/syntax/tests.rs`, `crates/tatic/src/testing.rs`,
`bin/repl.rs`, `jit/op_table_tests.rs`, `gate/tests/gate_mutants.rs`, every file with `PrimOp::<Variant>` (about 19;
the compiler lists them) or `use PrimOp::*` (three); `crates/tatic-wasm/src/wasm.rs` (a comment); `docs/syntax.md`,
`docs/TOUR.md`, `docs/proven.md`, `PARKED.md`.

**Interfaces (produced),** in `term.rs`:

```rust
#[derive(Clone, Copy)]
pub struct PrimOp(&'static tatic_wasm::machine::Row);
impl PrimOp {
    /// The operator of that name: a `Class::Word` row of `tatic_wasm::wasm::table()`.
    pub fn named(name: &str) -> Option<PrimOp>;
    pub fn name(self) -> &'static str;
    pub fn row(self) -> &'static tatic_wasm::machine::Row;
    pub fn value(self, x: i64, y: i64) -> Option<i64>; // body keeps the spelling `self.row().value`
}
// PartialEq, Eq: by name. Debug: the name.
```

`Term::write_bytes`, the `Prim` arm: `buf.push(2)`, the name's bytes, the two child hashes; a comment says why no
delimiter is needed (the tag and the buffer's length fix the name's length). `testing.rs`:
`pub(crate) fn op(name: &str) -> PrimOp`. Gone: the enum, `ALL`, the `name` match, `ROWS`, `syntax.rs#op_named`,
`op_table_tests.rs#every_prim_op_with_a_row_names_it`.

- [ ] **Step 1: the failing tests.** In `term.rs`'s test module:
  `named_is_exactly_the_word_rows` (for every name of `table().names()`, `PrimOp::named(n).is_some()` equals
  `row.class == Class::Word`; those names in table order are `add sub mul div mod lt le eq lt_u shl shr_u or`;
  `named("add") == named("add")` and `!= named("sub")`; `format!("{:?}", op)` is `add`; `named("nope")` is `None`).
  In `lang/syntax/tests.rs`, `the_new_operator_names_are_reserved`: `(lam (or) or)` and the same for `shl`, `shr_u`,
  `lt_u` are errors at byte 6 whose message starts `reserved word`; `(lam (a b) (shl a b))` parses and
  prints back as written. Expected: does not compile (no `named`).
- [ ] **Step 2: the handle, the hash, the reader.** `term.rs` as above. `syntax.rs`: `is_reserved` and the head atom
  ask `PrimOp::named`. `bin/repl.rs`: the help line lists the operators. Delete the "no source operator" notes
  (`wasm.rs`'s table doc, `op_table_tests.rs`).
- [ ] **Step 3: port the uses.** Every `PrimOp::<Variant>` becomes `op("<name>")` (`use crate::testing::op;`, by
  path where a local `op` shadows it), or `PrimOp::named("<name>").unwrap()` where the Ruling says; a pattern
  (`matches!`) tests `op.name()`. Operator lists keep their members and order, as names
  (`testing/fuzz_gen.rs`, `testing/ir_fuzz.rs`, `tests/syntax_fuzz.rs`, `verify/typing/tests.rs`): pinned draws must
  not move. `verify/decompile/tests.rs#next_arith` and `next_cmp` keep their two cycles as a `match op.name()`.
  `term.rs#prim_op_value_is_the_rows_value_at_width_64` keeps its cases, by name. `op_table_tests.rs#agree`: the
  first loop runs over `t.names()` filtered by `PrimOp::named`. Non-test code constructs no operator: if the compiler
  shows one, **STOP**. Check: `grep -rnE 'PrimOp::[A-Z]|PrimOp::\*' crates/` prints nothing.
- [ ] **Step 4: the swap test.** Rewrite `gate_mutants.rs#every_row_has_an_operator_swap_mutant`: `rows` are the
  table's names that `PrimOp::named` takes (at least two); for each `r`, `to` is the next of `rows`, wrapping; the
  subject is `compiled(..)` of the text `(lam (a b) (R a b))` (leak the built string for `src`); its code holds
  `Ins::row(r)`, the first is swapped for `Ins::row(to)` and the result differs from the code;
  `check(&format!("(lam (a b) ({r} a b)): {r} -> {to}"), &subject, mutated, Walk)`, printing the pair and its
  elapsed time. Delete `uncarried` and its asserts, the `carrier` match, the asserted name list, the arms for `lt_u`,
  `div` and `eq`, `local`, `straight`, and imports left unused. The doc says what spec section 4 says.
- [ ] **Step 5: run.** `cargo test -p tatic -j 6 --lib -- named_is_exactly_the_word_rows
  prim_op_value_is_the_rows_value the_new_operator_names_are_reserved op_table_agrees_at_n64_on_edges`. Expected:
  PASS; an operator that `try_compile` declines or that disagrees with `eval`: **STOP** with the pairs. Then the swap
  test alone, `--nocapture`, `-Kind gate -Detach`, with a watcher that ends when `run.json` has an `end` or `out.log`
  has had no new line for 10 minutes; on the deadline kill the wrapper's process tree by its PID and check for
  leftover `cargo` and test exes. Expected: PASS, 12 swaps rejected at `Walk`. A swap not `Rejected`, rejected at
  another layer, not settled (the last pair printed), or a panic of `check_frag` or `forged_rejected` (the unswapped
  carrier is not accepted): **STOP** with the pair, the verdict and the layer. Over 10 s in all, the test gets
  `#[ignore = "<its time>: one gate run per operator"]` and runs where the table tests run.
- [ ] **Step 6: the suites and the table tests.** Expected: PASS and `git status --short crates/tatic/tests/golden`
  empty (no golden is keyed by a hash). A golden that moves: **STOP**.
- [ ] **Step 7: docs.** `docs/syntax.md` 36-38: the reserved operator names; "the reader asks `PrimOp::named`, so a
  new Word row is an operator with no edit to the reader". `docs/TOUR.md` 183: the handle, nothing "indexed once".
  `docs/proven.md` 92-95 (the map is the handle) and 392 (the fuzz families' eight). `PARKED.md`: reword "Op
  identity: a name into the row table, or the row's meaning" (the name is taken; an operator as a checked term stays
  parked, trigger "a checked definition of an operator"); in "The gate's time on an operator swap that changes
  nothing" the evidence names the generic carrier and no pinned census terms; add "Dated census files no longer
  replay" (`census_replay` and `census_containment` assert a stored hash and every term with an operator changed
  hash; no tool at HEAD writes a census file; trigger: a gate change that needs a per-term A/B over the census rows;
  evidence `gate/tests/replay.rs`, `gate/tests/closure_containment.rs`) and "The fuzz families do not draw the new
  operators or a comparison as a value" (trigger: a decline or a bug the 25 routines and the operator table tests
  did not reach).
- [ ] **Step 8: commit.** "`PrimOp` is a handle on a table row, hashed by its name; one swap carrier for every
  operator", with the swap test's time.

### Task 5: Rows `and` and `xor`

**Files:** `crates/tatic-wasm/src/wasm.rs`, `encoding/proofs.rs`; `crates/church-bv/src/rewrite/term.rs` (its test);
`crates/tatic/src/lang/term.rs`, `lang/syntax/tests.rs` (their tests); `docs/syntax.md`, `bin/repl.rs` (the lists).

- [ ] **Step 1: the failing tests.** `wasm.rs`: `wasm_rows_are_closed_and_typed` gains the names `and`, `xor` after
  `or` and the cases `("and", 0)`, `("xor", 0)` (the array is 24); `the_operand_rule_admits_..` counts 23 names.
  church-bv `op_info_words_match_the_wasm_rows`: `("and", Some(("and", None)))`, `("xor", Some(("xor", None)))`, and
  its doc. `term.rs`: the operator list of `named_is_exactly_the_word_rows` ends `or and xor`;
  `prim_op_value_..` gains `and` of 12 and 10 is 8 and `xor` is 6. `the_new_operator_names_are_reserved` gains `and`
  and `xor`. Expected: FAIL (no such row).
- [ ] **Step 2: the rows,** after `or`: `circuit_row!("and", Class::Word, and_bv, "i64.and", |_, x, y| Some(x & y))`
  and the same for `xor` (`i64.xor`, `x ^ y`), with `pub fn and_bv(n)` and `pub fn xor_bv(n)` beside
  `encoding/proofs.rs#or_bv` (`bitwise(n, AND_TRUTH)`, `bitwise(n, XOR_TRUTH)`). The two lists of names in the docs.
- [ ] **Step 3:** `cargo test -p tatic-wasm -j 6 --lib`, `cargo test -p church-bv -j 6 --lib
  op_info_words_match_the_wasm_rows`, the tests of Step 1 with `op_table_agrees_at_n64_on_edges` and `gate_work`,
  `--test golden_wat`, and the swap test as in Task 4 Step 5 (14 swaps). Expected: PASS, goldens untouched. A
  gate-work line that moves because the table has two more rows: **STOP** with the lines.
- [ ] **Step 4: commit.** "Rows `and` and `xor`".

### Task 6: The corpus as source text, and the 25 routines installed

**Files:** `crates/tatic/src/testing.rs`; new `hd_corpus.rs` in `crates/tatic/src/testing/`; new
`hd_corpus_tests.rs` in `crates/tatic/src/jit/` (`#[cfg(test)] mod hd_corpus_tests;` in `jit.rs`, beside
`op_table_tests`); `gate/tests/gate.rs`, `jit/memory_cap_tests.rs`, `jit/stack_tests.rs` (the thread helper).

**Interfaces (produced):** `crate::testing::on_big_thread<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static)
-> R`; `crate::testing::hd_corpus::routines() -> Vec<(&'static str, String)>` (name, prefix text; panics naming the
line on a case outside the rule); `fn to_prefix(term: &str) -> Result<String, String>` (private).

- [ ] **Step 1: one thread helper** (its own commit, "One big-stack thread helper for tests"). Move `on_big_thread`
  to `testing.rs`; delete the two copies and their then unused `CHECK_STACK` imports; `gate/tests/gate.rs`:
  `pub(super) use crate::testing::on_big_thread as big;`. Run one test of `gate/tests/gate.rs` and one of
  `jit/stack_tests.rs` (`jit/memory_cap_tests.rs` has only ignored tests: it must build). Expected: PASS.
- [ ] **Step 2: the reader's failing tests,** in `hd_corpus.rs` (`pub(crate) mod hd_corpus;` in `testing.rs`) over
  a `to_prefix` that returns `Err`:
  `and(x, sub(0, x))` is `(lam (x) (and x (sub 0 x)))`; `add(and(x, y), shr1(xor(x, y), 0))` is
  `(lam (x y) (add (and x y) (shr_u (xor x y) 1)))`; `add(xor(x, y), shl1(and(x, y), 0))` is
  `(lam (x y) (add (xor x y) (shl (and x y) 1)))`; `xor(y, and(xor(x, y), sub(0, lt(x, y))))` is
  `(lam (x y) (xor y (and (xor x y) (sub 0 (lt_u x y)))))`; `foo(x, y)` and `shl1(x, 1)` are errors; `routines()` has
  25 entries and each parses (`support::samples::source`). Expected: FAIL.
- [ ] **Step 3: the reader.** `include_str!("../../../../docs/corpora/hd-own/cases.txt")`, read with `str::lines()`
  (the file is CRLF in the work tree); skip blank and `#` lines; split at the tab; the translation of spec section 3;
  binders are the used variables in the order `x y z`. Step 2's tests PASS.
- [ ] **Step 4: the routines' test,** `the_hd_routines_install_and_agree_with_eval`, on `on_big_thread`: 25 routines;
  for each a fresh `JitEngine`; for every tuple of `ir_fuzz::EDGES` at its arity, `jit.apply` equals `apply_term`;
  afterwards `(stats.compiled, stats.interpreted, stats.verification_failures, stats.declined_no_universal_proof,
  stats.declined_ill_typed) == (1, 0, 0, 0, 0)` and `jit.is_kernel_verified(h, arity)`. It prints each routine's name
  and elapsed time, collects every failing routine (name, stats, first differing tuple) and panics once with the
  list. First run `-Kind gate -Detach --nocapture` with a watcher as in Task 4 Step 5 (`peak_commit_mb` read
  afterwards). Expected: PASS, 25 installed. A routine not installed, a wrong answer, the memory cap reached or a
  routine not settled: **STOP** with the list (spec section 3: the choice is the user's). Over 10 s (the spec's "a
  few seconds") it gets `#[ignore = "<its time>: the 25 Hacker's Delight routines through the gate"]` and runs
  where the table tests run.
- [ ] **Step 5: commit.** "The 25 Hacker's Delight routines install from source text", with the time.

### Task 7: Close

- [ ] **Step 1:** the suites, the table tests, and by name with `-- --ignored` the swap test and the routines' test
  if ignored. Expected: PASS;
  `git diff --stat <Task 3's commit>..HEAD -- crates/tatic/tests/golden` is empty.
- [ ] **Step 2:** `ROADMAP.md`'s "Done when" for v0.16 against the runs: 25 installed (Task 6's run id), 14 swaps
  rejected (Task 5's). The milestone line stays until the user tags; `PARKED.md`'s "Widening the compilable
  fragment: more primitives" is deleted at the tag, not here.
- [ ] **Step 3:** the final whole-branch review (Opus; `superpowers:executing-plans`, "Final Review"), its fixes, then
  `status: done` in the spec and this plan, the target dir deleted, `Get-Process cargo,rustc,python` checked.

## Assumptions and unverified

- `git apply` onto the CRLF work files was tried only in a reviewer's scratch copy (endings kept, `core.autocrlf`
  true) and with `--check` here.
- Not measured (spec): the 25 routines inside the gate's work cap at 64 bits; the new swap pairs' layer and time;
  whether the gate accepts without the `call_dyn` hunk (a reviewer read the closure dispatch as needing it: the
  lowered dispatch emits an `eq` row and an `If`, the source reading a bare `eq_bit`); the two fuzz suites after
  stage A; whether two more table rows move a gate-work line.
- `docs/related-work/33-one-classifier-for-the-compiler-and-every-proof.md` describes `is_comparison` as of its date
  and is left as history.
