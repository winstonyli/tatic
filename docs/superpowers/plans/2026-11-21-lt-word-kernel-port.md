---
status: draft
---

# lt as a word on main, the kernel half Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Every term on main has one sort, `bv n`: `lt` becomes a 0/1 word (`lt_word`) that the kernel proves anywhere in a term, and the root-`lt` special cases go away; mining is unchanged.

**Architecture:** Port the kernel half of branch `lt-word` (decision e1, 2026-11-21): `ops_for`'s `lt` slot, the single sort in the proof compiler and the law provers, `witnessed`'s `lt` arm, the padded root-`lt` machine proof, and the join and conjecture keys that kept `lt` apart. The miner half (the 7 `lt` stream sets, the pool over `lt`, the `lt` held band, the gate's held-only mode) stays on the branch and is parked.

**Tech Stack:** Rust (crates `church-bv`, `tatic-wasm`), bash (`scripts/gate/`), `~/.claude/runs/run.ps1`.

**Spec:** the lt-word spike design on branch `lt-word` (docs/superpowers/specs/2026-11-19-lt-word-spike-design.md there, "End-state fit"), narrowed by e1; the finding is `docs/tier-cycle/`, "`lt` as a word pays on its own laws, counted only (the lt-word spike, 2026-11-20)". Code source: `git diff main...lt-word -- <file>`.

## Global Constraints

- Worktree `.worktrees/lt-word-kernel`, branch `lt-word-kernel` from main; merging is the user's call. Cargo target dir `C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltkernel` with `-j 10` (deleted when the plan lands); runs over a minute go through `run.ps1 -Affinity CFF -MaxMemGB 16` per LONG_RUNS.md (the gate 24); guards per `CLAUDE.md`, plus the non-test `cargo check -j 10 -p church-bv` (`lib.rs` denies dead code).
- Mining is unchanged: `streams.rs`, `miner/candidates.rs` (with `index_lt`), `driver.rs`, `classes.rs`, every `data/` file and every gate script stay main's. `Term::contains_op` is not ported (its only user is the branch's straggler filter).
- The class table and its key are unchanged; that is f1, a separate plan.

## Review Focus

1. A mined rule between an `lt` root and a word: main's miner proposes `lt`-rooted candidates (`miner/candidates.rs`, the straggler filter and the cross-side loop), and after this plan `join_usable` and `every_input_law` admit such a rule where before neither did; that and the `pool_conjectures` key are the only paths by which a count on main can move. The gate (Task 2) is the check: every count equal, else stop.
2. Two `lt` roots: still closed by `rewrite_plan`'s `lt_roots` path, now at sort `bv n` (`machine::lt_computes_and_its_laws_are_found_by_the_encoding_search`, `rewrite/tests.rs`'s `lt` cases).
3. An `lt` root against an equal word root: the join may step between them, the scoring screen counts no fallback (`fallback_counts_no_mixed_root_pair`).
4. An operator with no witness in `witnessed`: `unreachable!` naming it, never a silent `xor` witness (all eight are matched; no test reaches it).
5. The `lt` witness at the word: `tatic-wasm`'s `lowering_and_lt_witnesses_check`, pointed at `good_lt_word`, checks n = 1 and 4 as before (the width-1 `lt_u` chain is checked inside it).

## End-state fit

| Change | Target location | Replaces | Deletes |
|---|---|---|---|
| `lt_word(n)` beside `lt_u`; `ops_for` slot 5 | `crates/tatic-wasm/src/encoding/gates.rs`; `crates/church-bv/src/rewrite/term.rs#ops_for` | `lt_u(n)` in `ops_for` | the "only at the root" doc line |
| `good_lt_word(n)`: the borrow then `n - 1` false bits | `crates/tatic-wasm/src/encoding/good.rs` | `good_lt` (one test user) | `good_lt` |
| one sort `bv n` | `rewrite/plan.rs`, `rewrite/laws.rs`, `rewrite/rules.rs`, `rewrite/values.rs`, `search.rs` | the `bv_ty(1)` cases | `Compiler::ty`, `law_proof`'s root type, `every_input_law`'s `m`, `k_var_law_to`'s `ty` |
| root `lt` padded to the word | `machine.rs#tree_proof` | the 1-bit `cong_n` wrapper | its branch |
| `witnessed`'s `lt` arm, `unreachable!` default | `rewrite/plan.rs#witnessed` | `lt` falling to the `xor` witness | nothing |
| join and conjecture keys | `rewrite/join.rs#join_usable`, `machine.rs#pool_conjectures` | the `is_lt` guard, the `(class, root is LT)` key | both |
| `Machine::comparable` (new, not on the branch) | `machine.rs` | `moore_encoding`'s `last` test and the screen's copy of it | the copy |
| tests; the parked miner half | `rewrite/lt_word_tests.rs` (new); `PARKED.md` | nothing | nothing |

Kept: `rewrite_plan`'s `lt_roots` path, since `prove_eq` has no operand congruence (`rewrite/join.rs#prove_eq`); `Machine::last` (the machine's output for a root `lt` is one bit); `lt_u` (the wasm rows and JIT gates).

---

### Task 1: `lt` as a word, one sort, the keys

**Files:** the eight `church-bv` files above, `rewrite.rs`, `crates/tatic-wasm/src/encoding/{gates,good,tests}.rs`; create crates/church-bv/src/rewrite/lt_word_tests.rs.

**Interfaces:** produces `pub fn lt_word(n: usize) -> Expr` and `pub fn good_lt_word(n: usize) -> (Expr, Expr)` (`GoodBv a -> GoodBv b -> GoodBv_n (lt_word a b)`) in `tatic-wasm`'s encoding, re-exported where `lt_u` is; `Machine::comparable(&self, other: &Machine) -> bool`; `k_var_law_to(n, k, sides, finish)`.

- [ ] **Step 1: Write the failing tests.**
    - `lt_word_tests.rs`: the branch's file minus `good_lt_word_checks`, its module doc "`lt` as a 0/1 word: its value, rules mixing it with words, and machine laws under word operators.", and `a_three_variable_nested_lt_rule_proves`'s doc without "(spec item 5; ...)". Register it in `rewrite.rs` (`#[cfg(test)] mod lt_word_tests;`).
    - The branch's `fallback_counts_no_mixed_root_pair` (join.rs) and `a_root_lt_groups_with_a_same_valued_word` (machine.rs), verbatim.
    - `lt_computes_and_its_laws_are_found_by_the_encoding_search` expects `lit(n, ..)` (and its `lt_u computes` comment names `lt_word`); `encoding/tests.rs`'s `good_lt n=` test calls `good_lt_word(n)` (name `good_lt_word n=`).
- [ ] **Step 2: See them fail.** `cargo test -j 10 -p church-bv --lib -- lt_word mixed_root_pair a_root_lt_groups machine::lt_computes` — Expected: compiles, the new tests fail at run time (e.g. `join_usable` refuses the `lt` rule, `normalize` gives a 1-bit literal); `cargo test -j 10 -p tatic-wasm --lib lowering_and_lt_witnesses_check` — Expected: compile error, `good_lt_word` not found.
- [ ] **Step 3: Implement** as `git diff main...lt-word` has these files, with these deviations: `lt_word` lives in `gates.rs`; `good_lt_word(n)` replaces `good_lt` and `good_lt_into` (the borrow chain's result, padded with `n - 1` false bits and `good_bit(false)` witnesses); `witnessed`'s arm is `LT => (lt_word(n), shared_lemma(job, format!("good_lt_word{n}"), |_| good_lt_word(n)).0)`; no `contains_op`; `Machine::comparable` is used by `moore_encoding` and by `machine_fallback`'s screen (each side parsed once; `screened` needs both parsed and comparable), whose comment names it instead of restating it. `laws.rs`'s `lt_roots` comment takes the branch's wording.
- [ ] **Step 4: See them pass.** the two Step 2 commands — Expected: pass. Then both libs through `run.ps1 -Kind probe -Name ltk-t1-lib` (`cargo test -j 10 -p church-bv -p tatic-wasm --lib`) — Expected: exit 0.
- [ ] **Step 5: Commit** `feat(rewrite): lt is a 0/1 word, one sort for every term (e1)`.

### Task 2: the gate and the docs

**Files:** `docs/TOUR.md`, `PARKED.md`, `docs/tier-cycle/08-the-floor-the-join-and-the-law-generator.md`, `docs/tier-cycle/12-the-rewriter-and-the-mined-rules.md`, this plan's front matter.

- [ ] **Step 1: Build A and B** (`CARGO_TARGET_DIR=<the target dir> cargo build --profile sweep -j 10 -p church-bv` through `run.ps1 -Kind probe`; each a full fat-LTO build, several minutes): A at `git merge-base main HEAD` in a throwaway `git worktree add --detach`, removed after; B at HEAD. Copy each `<the target dir>/sweep/church-bv.exe` to `"$LOCALAPPDATA/claude-runs/tatic/ltk-exes/{a,b}.exe"`; record commits and sha256.
- [ ] **Step 2: Run the gate** from the main checkout (it needs `tools/runs`' built `runs.exe`, which only main has; its `data/` and gate scripts are this branch's, since mining is unchanged; the row lands in main's `docs/runs.md`), untimed, all three salts (the pre-registered check; A is a fresh exe, so expect an arm-cache miss): `run.ps1 -Kind gate -Name ltk-gate-ab -Affinity CFF -MaxMemGB 24 -Detach -Command "bash -c 'JOBS=3 ARM_CACHE=C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/arm-cache bash scripts/gate/streams_ab.sh C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltk-exes/a.exe C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltk-exes/b.exe 1 2 3'"`, with a watcher on `run.json`'s `end`. Expected: `streams_ab: rules same in 9 of 9 loops; 0 of 6 arms failed`, and equal M, held-out M per band and work counts per salt. A difference: stop, report the first differing loop and its rules diff, do not land.
- [ ] **Step 3: Docs.**
    - TOUR: the `rewrite/` tests line takes the branch's wording (adds `rewrite/lt_word_tests.rs`).
    - PARKED: the branch's hunks for "Defined operators inside `Term`" (drops `Compiler::ty`) and "Operators as an `enum Op`" (`good_lt_word`, the `good_lt_word` arm), with `good_lt_into` read as `good_lt_word`; that entry's "not reached on main ... (lt-word item 5)" becomes "`witnessed` names all eight operators and ends in `unreachable!`". New entry "**`lt` as a word in the miner (lt-word's miner half)**": what, the miner half on branch `lt-word` (`git diff --stat main...lt-word`); why parked, by decision e1 (2026-11-21): it moves every lt-free baseline and its control held-out M was 2.0% higher pooled; trigger, a goal-2 milestone that needs `lt` under `and`/`or`/`xor`; evidence, the doc 12 section; status, parked.
    - Doc 08's join paragraph: "keeps `lt` at the root" gains "(dropped with the single sort, 2026-11-21)".
    - Doc 12's lt-word section: "The code is on branch `lt-word`, not merged" becomes: the kernel half is ported (this plan), and the gate on main's arms moved no count (run id); the miner half stays on the branch (PARKED).
    - PARKED "Boolean combinations of comparisons": its rule-side line links the new miner-half entry instead of restating it.
- [ ] **Step 4: Checks**: the guards, `cargo check -j 10 -p church-bv`; front matter `status: done`.
- [ ] **Step 5: Commit** `docs: lt as a word on main (kernel half); the miner half parked (e1)`.
