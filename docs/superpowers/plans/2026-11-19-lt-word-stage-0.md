---
status: done
---

> Closed 2026-12-03 (the 2026-12-02 cleanup, DC5 b). The stage landed on main from branch `ltminer`, not task by task
> from this plan, so its boxes were never ticked: 2967a15 (the set list, `held_lt.rs`, `held_lt.txt`, the gate's wave)
> and 806d44a (`LT_ON_TOP`, opt-in by decision v1, 2026-11-27). What is left is `PARKED.md`, "Serve `lt` on top by
> default". The `lt-word` branch (last commit 2026-11-21, 32 ahead of main and 233 behind) is not touched by this.

# lt as a word, stage 0: lt laws in, measured at root-only lt (arm A) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Serve lt laws to the loops, generate a held-out file of laws that need a fact about `lt`, score it in the gate, and run arm A (root-only `lt`) on it, with no kernel change.

**Architecture:** `streams.rs` gains a set list (the 56 sets then 7 `{LT, op}` pairs) that joins its memo key; `pool_conjectures` drops its root-`lt` flag; a new `held_lt.rs` holds the class test, an ignored generator and the file reader; the gate scores `held_lt.txt` as a separate wave with its own rows file, and gains a held-only cell (P) for stage 1. Arm A is the stage-0 exe, frozen outside `target`, run through the gate.

**Tech Stack:** Rust (crate `church-bv`), bash (`scripts/gate/`), `~/.claude/runs/run.ps1`.

**Spec:** `docs/superpowers/specs/2026-11-19-lt-word-spike-design.md` ("Stage 0", items 1-7 and the Arm A paragraph).

## Global Constraints

- Everything lands on branch `lt-word` in the worktree `.worktrees/lt-word`, never on main ("Anti-goal: any edit to main's code before stage 1 is approved to keep"). Findings reach main as prose, after stage 1.
- `regenerate_held` is not rerun; `data/held_{11,13,15,17}.txt` stay main's.
- The class table and its key are unchanged (`classes.rs`'s `lt` flag in `class_hash`, every held header, `the_full_table_is_pinned`).
- Cargo: `-j 10`, `CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword` (one cargo per target dir); every bare `cargo` line below omits it for brevity and needs that prefix in the same command (each shell call is fresh, so an earlier `export` is gone). Any build, test or run over about a minute goes through `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind <kind> -Name <name> -Affinity CFF -Command "<cmd>"`, called from bash in the worktree (its row lands in the worktree's `docs/runs.md`).
- Exe paths in `-Command` and in gate arguments use 8.3 short names (`C:/Users/WINSTO~1/...`): a space splits them.
- Never let python read stdin (`python -P f.py < /dev/null` only).
- Before each commit: `git diff --stat`, explicit pathspecs, and the guards `bash scripts/check/{size,test_placement,tour,cite,layout,front_matter}_check.sh`; commit messages end with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Never push, tag or bump.
- `lib.rs` has `#![deny(dead_code, unused_imports)]`: an item or import only tests use is `#[cfg(test)]` (or sits inside the test fn). `cargo test` compiles with everything used, so before each code commit also run the non-test `cargo check -j 10 -p church-bv` (same target dir).

## Review Focus

1. `held_lt.txt` missing or written under another class key: `scope_extras` must fail loudly with the regenerate command, not serve extras that include held laws (the shared `parse_held`, tested by `a_held_header_for_another_key_fails` in Task 4; `held_lt_laws` panics with `REGENERATE_HELD_LT` on a read or header failure, the `unwrap_or_else(panic!)` shape of `held_laws`, untested since the path is fixed).
2. A test fixture or a real run with no `held_lt.txt`: the control bands, the table rows and `held.txt` are byte-for-byte what they were (Task 7, the existing `test_gate.sh` cases run unchanged; the lt cases remove the file after).
3. A fresh class-test variable (index 3 or 4) reaching `twin_key`, which indexes `to[i]` for `i < 3` and panics: `twin_key` runs only on the original laws, before the class test (Task 4, the order in `regenerate_held_lt`; `class_test` never calls it, and its test cases run it on laws that get fresh variables).
4. Cell P pointed at a source arm with a missing loop rules file: the cell fails (`failed 1`), it does not report a zero M (Task 7, case "held-only: a missing rules file fails the cell").
5. Two generators in one process at the same salt and levels but different set lists: they get different sequences (Task 1, `the_set_list_joins_the_sequence_memo`).

## End-state fit

| Change | Target location | Replaces | Deletes |
|---|---|---|---|
| `lt_stream_sets`, `stream_sequences_over`, set list in `build_streams` and the memo key | `crates/church-bv/src/streams.rs` | the 56-set sequence as the only one | nothing |
| the held-file trio (`held_header`, `held_text`, `parse_held`) takes a label; readers append their regenerate command | `classes.rs` | the fixed `"laws"` label; `parse_held` naming `REGENERATE_HELD` | nothing (no second trio for lt) |
| class test, generator, reader, `data/held_lt.txt` | new `crates/church-bv/src/held_lt.rs`, `crates/church-bv/data/` | nothing | nothing |
| grouping key without the `lt` flag | `machine.rs#pool_conjectures` | `(class, root is LT)` | the flag and its comment |
| extras' twin filter reads the lt file | `driver/extras.rs#scope_extras` | control files only | nothing |
| `bands`/`held` by pattern, lt wave, `held_lt_bands.txt`, `held_lt_total.txt`, the lt file in the cache key, `--held-only` (cell P) | `scripts/gate/streams_ab.sh`, `scripts/gate/test_gate.sh` | digit-only bands, A/B-only arms | nothing |

All of it is spike code: the branch is kept or dropped at stage 1's verdict (spec, "End-state fit" and "What a no means").

---

### Task 0: Worktree

**Files:** none tracked (`.git/info/exclude` is local).

- [ ] **Step 1: Make the worktree**

```bash
cd "/c/Users/Winston Li/Documents/GitHub/tatic"
mkdir -p .worktrees
grep -qx '.worktrees/' .git/info/exclude || echo '.worktrees/' >> .git/info/exclude
git check-ignore -q .worktrees && git worktree add .worktrees/lt-word -b lt-word
mkdir -p .worktrees/lt-word/tools/runs/target/release
cp tools/runs/target/release/runs.exe .worktrees/lt-word/tools/runs/target/release/
```
Expected: `git worktree list` shows `.worktrees/lt-word [lt-word]`. (`runs.exe` is gitignored, so a new worktree has none; `streams_ab.sh` exits without it. The copy is byte-identical, so it hashes as main's.) No separate baseline: if Task 1's first full run fails, rerun it at the branch point (`git stash`) to tell main's failures from the change's.

### Task 1: The set list (spec items 1 and 3)

**Files:**
- Modify: `crates/church-bv/src/streams.rs` (`stream_sets` :59, `stream_sequences` :222-233, `build_streams` :236-238, tests :282-302)

**Interfaces:**
- Produces: `pub fn lt_stream_sets() -> Vec<Vec<usize>>` (`[ADD, AND, OR, XOR, SUB, SHL1, SHR1]`, each as `vec![LT, op]`, in that order); private `fn all_stream_sets() -> Vec<Vec<usize>>`; `pub fn stream_sequences_over(sets: &[Vec<usize>], salt: usize, levels: &[usize]) -> Vec<std::sync::Arc<Vec<(Term, Term)>>>`; `fn build_streams(sets: &[Vec<usize>], salt: usize, budget: usize, levels: usize, threads: usize) -> Vec<Vec<((Term, Term), usize)>>`. `stream_sequence(salt, levels)` and `stream_sequences(salt, levels)` keep their signatures and call `stream_sequences_over(&all_stream_sets(), ..)`.

- [ ] **Step 1: Write the failing test** (in `streams.rs`'s tests)

```rust
#[test]
fn the_set_list_joins_the_sequence_memo() {
    let a = stream_sequences_over(&[vec![LT, ADD]], 1, &[STREAM_LEVELS]);
    let b = stream_sequences_over(&[vec![LT, AND]], 1, &[STREAM_LEVELS]);
    assert!(!a[0].is_empty() && a[0] != b[0]);
}
```
and change the four direct `build_streams` calls (:283, :284 and both on :300) to pass the 56 sets first: `build_streams(&stream_sets(), 1, 2000, 2, 4)` etc.

- [ ] **Step 2: Run it to verify it fails**

Run (the target dir's first, cold build): `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name ltw-t1-red -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword cargo test -j 10 -p church-bv --lib streams::'"`
Expected: compile errors, `stream_sequences_over` not found. Check `peak_commit_mb` in `run.json` and size later runs' `-MaxMemGB` from it.

- [ ] **Step 3: Implement** in `streams.rs`

`lt_stream_sets` as in Interfaces; `all_stream_sets` = `stream_sets()` then `lt_stream_sets()`. `build_streams` takes `sets` in place of `let sets = stream_sets();`. `stream_sequences_over` is today's `stream_sequences` body with the memo key widened to `(Vec<Vec<usize>>, usize, usize)` (sets, salt, levels; `SharedMemo` needs only `Eq + Hash`) and `build_streams(sets, ..)`. The two wrappers call it with `&all_stream_sets()`. Doc comments: the served sequence is the 63-stream round-robin. `regenerate_held` is left as it is (it is not rerun; a rerun would now read the 63-stream sequence and move the control files).

- [ ] **Step 4: Run the tests**

Run: `cargo test -j 10 -p church-bv --lib streams::`, then the whole lib through `run.ps1 -Kind probe -Name ltw-t1-lib -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=... cargo test -j 10 -p church-bv --lib'"`. Every later full `--lib` run goes through `run.ps1` the same way.
Expected: PASS, both. The ignored pins are not run here (Task 3).

- [ ] **Step 5: Commit**

TOUR: `docs/TOUR.md` streams bullet (:51) gains the set list (`crates/church-bv/src/streams.rs#lt_stream_sets`): the served sequence is the round-robin of the operator-set streams, the 56 pairs and triples then the 7 `lt` pairs. Run `bash scripts/check/tour_check.sh`.
```bash
git add crates/church-bv/src/streams.rs docs/TOUR.md
git commit -m "feat(streams): a set list joins the sequence and its memo key; the served sequence adds the 7 lt pairs"
```

### Task 2: The grouping key without the lt flag (spec item 2)

**Files:** Modify `crates/church-bv/src/machine.rs` (`pool_conjectures` :593-600; test beside `pool_conjecture_heads_are_the_least_whatever_the_pool_order` :621).

This comes before the re-pin: `stream_laws` groups through `pool_conjectures` (streams.rs:183), so the change moves the 7 lt streams' laws (the 56 control streams hold no `lt` and do not move).

- [ ] **Step 1: Write the failing test**

```rust
#[test]
fn a_root_lt_groups_with_a_same_valued_word() {
    let (lt, word) = (parse_term("lt(x, y)"), parse_term("and(lt(x, y), sub(0, -1))"));
    let got = pool_conjectures([(0, lt), (1, word)], 4, 3);
    assert_eq!(got.len(), 1);
    assert!(got[0] == (lt, word) || got[0] == (word, lt));
}
```

- [ ] **Step 2: Run it to verify it fails**
Run: `cargo test -j 10 -p church-bv --lib machine::a_root_lt_groups`
Expected: FAIL, `got.len()` is 0 (the flag keeps the two apart).

- [ ] **Step 3: Implement**: the group key is `memo.class(&t)` (`HashMap<u32, ..>`); delete the flag and the comment "a comparison (one-bit result) never equals an n-bit term". The class table keeps its own root-`lt` keying (`class_hash`, classes.rs:176): `normalize`, `canonical` and `twin_key` still tell a root `lt` from an and-rooted term (spec, "Non-goals").

- [ ] **Step 4: Run the crate's tests**
Run: the whole lib through `run.ps1` (Task 1 Step 4's shape, `-Name ltw-t2-lib`)
Expected: PASS, including `laws_survive_a_law_file` and `pool_conjecture_heads_are_the_least_whatever_the_pool_order` unchanged.

- [ ] **Step 5: Commit**
```bash
git add crates/church-bv/src/machine.rs
git commit -m "feat(machine): pool conjectures group a root lt with a same-valued word"
```

### Task 3: Re-pin the stream sequences

**Files:** Modify `crates/church-bv/src/streams.rs` (`stream_sequences_are_pinned` :342, `stream_sequences_are_pinned_at_salt_0` :350).

The pins are taken once, on the final sequence (after Tasks 1 and 2); any later change to grouping, filters or sets reruns this task.

- [ ] **Step 1: Run the ignored pins** (they fail: the sequences moved)

Run: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name ltw-t3-pins -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword cargo test -j 10 -p church-bv --lib streams::stream_sequences_are_pinned -- --ignored --nocapture'"`
Expected: two FAILs, each after a `PINNED salt <s>, <levels> growths: <n> laws, digest 0x...` line per level (`assert_sequences_pinned` prints before asserting).

- [ ] **Step 2: Paste the printed counts and digests** into the two tests' arrays (levels `STREAM_LEVELS` and `deep`), nothing else.

- [ ] **Step 3: Rerun Step 1's command**
Expected: both PASS. Expect counts above main's (58125 / 230801 at salt 1, 58440 / 230399 at salt 0), since the lt streams add laws; the merge keeps a law at its first appearance only, so a count at or below main's is a finding to look at, not a failed step.

- [ ] **Step 4: Commit**
```bash
git add crates/church-bv/src/streams.rs
git commit -m "test(streams): re-pin the 63-stream sequences"
```

### Task 4: The class test and the generator (spec items 4-6)

**Files:**
- Create: `crates/church-bv/src/held_lt.rs`
- Modify: `crates/church-bv/src/lib.rs` (`mod held_lt;` after `mod host;`), `crates/church-bv/src/classes.rs` (the held-file trio :603-636 and its two tests :660-673), `docs/TOUR.md` (:45)

**Interfaces:**
- Consumes: `stream_sequences_over`, `lt_stream_sets` (Task 1); `stream_sequence`, `residue`, `STREAM_LEVELS`, `STREAM_VARS` (streams.rs); `held_levels`, `HELD_SALT` (classes.rs, the latter `#[cfg(test)]`); `twin_key` (search.rs:529); `Term::is_law` (term.rs:406); `ValueMemo::exhaustive`, `agree` (rewrite/values.rs:218, :201).
- Produces: in `classes.rs`, the held-file trio takes the file's label: `fn held_header(what: &str, band: usize) -> String` (`"held {what} of size {band}, class key fnv .., table size {SIZE}"`; `"laws"` gives today's text byte for byte, which `held_files_match_the_key` checks), `#[cfg(test)] pub fn held_text(what: &str, band: usize, laws: &[(Term, Term)]) -> String`, `pub fn parse_held(what: &str, band: usize, text: &str) -> Result<Vec<(Term, Term)>, String>`. `parse_held`'s `Err` states only the mismatch (`held-out header .. is not ..`); each reader appends its own regenerate command in its panic, as `held_laws` already does for a read error (so `held_laws` panics `"{e} ({REGENERATE_HELD})"`, and `a_held_header_for_another_key_fails` asserts `e.contains("is not")`). The callers at :635, :653, :662, :670, :672 pass `"laws"`. This stands in for the spec's `pub(crate)` header function taking a label (item 4): `held_text` and `parse_held` already wrap the header, so `held_header` stays private. In `held_lt.rs`: `#[cfg(test)] fn held_lt_path() -> std::path::PathBuf` (`CARGO_MANIFEST_DIR/data/held_lt.txt`), `#[cfg(test)] #[derive(Debug, PartialEq, Eq)] enum ClassTest { NoLtBelow, OverCap, Holds, Kept }`, `#[cfg(test)] fn class_test(a: &Term, b: &Term) -> ClassTest`. The tests and `regenerate_held_lt` are top-level `#[test]` items in `held_lt.rs`, as in `classes.rs` (no `mod tests`), so the generator's path is `held_lt::regenerate_held_lt`. Until Task 6 adds the reader, every item and import in the module is test-only, so its `use` lines carry `#[cfg(test)]` (Global Constraints' `cargo check` catches a miss).

The class test, as the spec fixes it (item 5): replace each `lt` subterm, innermost first (post-order, `a` then `b`), by a fresh variable `Term::v(3 + i)`; two `lt` subterms share one when their operand pairs, after the inner replacements, are equal once every `add`, `and`, `or`, `xor` node in them has its two children sorted by `Term::cmp` (recursively; `lt`, `sub`, `shl1`, `shr1` keep their order). The replacement pass also counts the `lt` subterms strictly below each side's root: none on either side is `NoLtBelow` (a root `lt` alone is not a fact about `lt`). More than 2 fresh variables (over 5 in all) is `OverCap`. Then `ValueMemo::exhaustive(4, 3 + fresh)` (a fresh memo per law) and `agree(a', b')`: `Holds` if they agree, else `Kept`.

- [ ] **Step 1: Write the failing test** (in a new `held_lt.rs`, with `mod held_lt;` added to `lib.rs` so it compiles)

```rust
#[test]
fn the_class_test_keeps_only_laws_that_need_an_lt_fact() {
    let t = |a: &str, b: &str| class_test(&parse_term(a), &parse_term(b));
    assert_eq!(t("and(lt(x, y), lt(y, x))", "0"), ClassTest::Kept); // an order fact
    assert_eq!(t("and(lt(x, y), sub(0, -1))", "lt(x, y)"), ClassTest::Kept); // the 0/1 range is a fact too
    assert_eq!(t("or(lt(x, y), lt(x, y))", "lt(x, y)"), ClassTest::Holds); // Boolean algebra, shared across sides
    assert_eq!(t("xor(lt(add(x, y), z), lt(add(y, x), z))", "0"), ClassTest::Holds); // congruence up to commutation
    assert_eq!(t("xor(lt(lt(x, y), z), lt(lt(x, y), z))", "0"), ClassTest::Holds); // innermost first
    assert_eq!(t("lt(x, x)", "0"), ClassTest::NoLtBelow);
    assert_eq!(t("and(lt(x, y), and(lt(y, z), lt(z, x)))", "0"), ClassTest::OverCap);
}
```

- [ ] **Step 2: Run it to verify it fails**
Run: `cargo test -j 10 -p church-bv --lib held_lt::`
Expected: compile errors (`class_test`, `ClassTest` missing).

- [ ] **Step 3: Implement** the trio's label argument, `class_test` (with private helpers for the replacement and the sort) and the ignored generator:

`#[test] #[ignore] fn regenerate_held_lt()`, in this order (spec items 4 and 6):
1. `seq = stream_sequences_over(&lt_stream_sets(), HELD_SALT, &[held_levels(17)]).pop().unwrap()`.
2. Served keys: `twin_key` of every law in `residue(&stream_sequence(s, STREAM_LEVELS), p, 0, 300)` for `s` in 1..=3 and `p` in 1..=3 (keys that are `None` are skipped).
3. For each law of `seq` in order: drop it if `!a.is_law(b, STREAM_VARS)`; drop it if `twin_key` is `None`; drop it if its key is a served key; drop it if its key was already kept (first in sequence order wins); then `class_test`, keeping `Kept`. A key enters the kept set only when its law is `Kept` (a refinement of the spec's "one law per twin_key", read as one kept law per key), so a twin that fails the class test does not block a later one that passes, and "duplicate keys" counts twins of kept laws.
4. Print one line per size (the larger side's `size()`), ascending: `HELD_LT size <s>: <kept> kept, <over> over the variable cap`, then one line with the drop counts: `HELD_LT dropped: <notlaw> not is_law, <nokey> no twin key, <served> served twins, <dup> duplicate keys, <nolt> no lt below a root, <holds> hold without lt facts`.
5. The band is the smallest size with at least 1000 kept laws: write `held_text("lt laws", band, first 1000 of that size in sequence order)` to `held_lt_path()` and print `HELD_LT band <s>: 1000 of <kept> kept laws`. With no such size, panic `no size has 1000 kept lt laws` after the prints, writing nothing.

- [ ] **Step 4: Run the tests**
Run: `cargo test -j 10 -p church-bv --lib held_lt::` then the whole lib through `run.ps1` (`-Name ltw-t4-lib`; it runs `held_files_match_the_key` and the two edited classes tests), `cargo check -j 10 -p church-bv` and `bash scripts/check/size_check.sh` (classes.rs must stay under 1000 lines; held_lt.rs's tests under 300, `test_placement_check.sh`)
Expected: PASS.

- [ ] **Step 5: Commit**
TOUR (:45): beside the classes bullet, `held_lt.rs` (`crates/church-bv/src/held_lt.rs#class_test`): the held-out laws that need a fact about `lt`, and the class test that picks them. Glossary: "class test" if the tour's glossary lists the held terms (:163). Run `tour_check.sh`.
```bash
git add crates/church-bv/src/held_lt.rs crates/church-bv/src/lib.rs crates/church-bv/src/classes.rs docs/TOUR.md
git commit -m "feat(held_lt): the class test and the lt held-out generator"
```

### Task 5: Generate `held_lt.txt` (the stage-0 pass condition)

**Files:** Create `crates/church-bv/data/held_lt.txt` (written by the generator).

- [ ] **Step 1: Run the generator**

Run: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name ltw-t5-held -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword cargo test -j 10 -p church-bv --lib held_lt::regenerate_held_lt -- --exact --ignored --nocapture'"`
Expected: exit 0, `1 passed` (not `0 passed`: a wrong path matches nothing and exits 0), a `HELD_LT band <s>: 1000 of <kept> kept laws` line, and `crates/church-bv/data/held_lt.txt` with 1001 lines. Duration unmeasured: three 63-set sequences at 2 growths (salts 1-3; each about 58k laws) plus the 7 lt streams at 4 growths; expect minutes, not hours (`regenerate_held` took 13-300 s for one sequence).

**Stop here if it panics** (`no size has 1000 kept lt laws`): stage 0 fails (spec, "Stage 0 passes"); report the histogram and drop counts to the user, who decides how the sequence weights the lt streams. Build nothing further. Any other panic in the generator on lt terms is a finding, handled as in Task 8 Step 2.

- [ ] **Step 2: Commit**
```bash
git add crates/church-bv/data/held_lt.txt
git commit -m "data: held_lt.txt, the band of lt laws the class test keeps"
```

### Task 6: The reader and the extras' twin filter (spec item 7, `driver.rs`)

**Files:** Modify `crates/church-bv/src/held_lt.rs`, `crates/church-bv/src/driver.rs` (`scope_extras` :722-730).

**Interfaces:**
- Consumes: `parse_held` (Task 4).
- Produces: `pub(crate) fn held_lt_laws() -> Vec<(Term, Term)>`: reads `held_lt_path()`, takes the band from the first line (`strip_prefix("held lt laws of size ")`, up to the first `,`; an unreadable band is band 0, so the header check fails), and returns `parse_held("lt laws", band, &text)`; a read or header failure panics `"{e} ({REGENERATE_HELD_LT})"`, with `REGENERATE_HELD_LT = "cargo test -p church-bv --lib held_lt::regenerate_held_lt -- --exact --ignored --nocapture"`. `held_lt_path` and the imports the reader uses (`Term`, `parse_held`) lose `#[cfg(test)]`; `class_test`, `ClassTest` and the generator's imports stay test-only.

- [ ] **Step 1: Write the failing test**

```rust
#[test]
fn the_held_lt_file_reads() {
    let laws = held_lt_laws();
    let band = laws[0].0.size().max(laws[0].1.size());
    assert_eq!(laws.len(), 1000);
    assert!(laws.iter().all(|(a, b)| a.size().max(b.size()) == band));
}
```

- [ ] **Step 2: Run it to verify it fails**
Run: `cargo test -j 10 -p church-bv --lib held_lt::`
Expected: compile error (`held_lt_laws` missing).

- [ ] **Step 3: Implement** `held_lt_laws` as in Interfaces. In `scope_extras`, `held` becomes `HELD_BANDS.into_iter().flat_map(held_laws).chain(crate::held_lt::held_lt_laws()).collect()`.

- [ ] **Step 4: Run the crate's tests**
Run: the whole lib through `run.ps1` (`-Name ltw-t6-lib`), then `cargo check -j 10 -p church-bv`
Expected: PASS (including `no_extras_without_rounds` and `no_extras_sequence_when_mines_take_none`).

- [ ] **Step 5: Commit**
TOUR (:98, flow item 6): the extras' twin filter also drops the lt held laws (`crates/church-bv/src/held_lt.rs#held_lt_laws`). Run `tour_check.sh` and `cite_check.sh`.
```bash
git add crates/church-bv/src/held_lt.rs crates/church-bv/src/driver.rs docs/TOUR.md
git commit -m "feat(driver): the extras' twin filter drops the lt held laws"
```

### Task 7: The gate (spec item 7, scripts)

**Files:** Modify `scripts/gate/streams_ab.sh`, `scripts/gate/test_gate.sh`.

**Interfaces (bash):**
- `bands <ERE>`: the data files whose band token matches, `sed -nE "s/^held_($1)\.txt\$/\1/p" | sort -n`. Control calls pass `'[0-9]+'`, the lt call passes `lt`.
- `held <exe> <rules> <arm dir> <label> <ERE> <rows file>`: as today, over `bands "$5"`, rows to `$3/$6`, temp dir `$3/held_out.${6%.txt}.$4`; the `ABLATED`/`ENV` lines still go to `$3/held_lines.txt` (`untaken` and `changed` read them). Every existing call passes `'[0-9]+' held_bands.txt` (arm loop, `table`); the cache key's `mapfile -t hf < <(bands)` (:130) becomes `bands '[0-9]+'` (a bare call matches nothing and silently drops the control files from the key).
- `held_only <salt>`: cell P (below).
- Mode: `streams_ab.sh --held-only <exe> <source run dir> <source arm letter> <salts...>`; otherwise unchanged (`<exe A> <exe B> <salts...>`).

- [ ] **Step 1: Write the failing cases** in `test_gate.sh`, after the "held: the total is the loops' M" case (bands 9, 11, 15, 17 are in place there), each removing `held_lt.txt` after:

```bash
echo 5 > "$T/root/crates/church-bv/data/held_lt.txt"
for l in 1 2 3; do mkdir -p "$T/fakelt/s1_B/cold_streams_streams_${l}_none"; echo "rule $l" > "$T/fakelt/s1_B/cold_streams_streams_${l}_none/rules.txt"; done
gate fakelt "$(cygpath -w "$T/F.exe")" 1 > /dev/null
ok "held lt: the control rows are unchanged" "$(paste -sd'|' "$T/fakelt/s1_B/held_bands.txt")" "$(paste -sd'|' "$T/fake/s1_B/held_bands.txt")"
ok "held lt: the control total is unchanged" "$(cat "$T/fakelt/s1_B/held.txt")" "$(cat "$T/fake/s1_B/held.txt")"
ok "held lt: a row per loop, apart" "$(paste -sd'|' "$T/fakelt/s1_B/held_lt_bands.txt")" "1 lt 1000 50 950|2 lt 1000 50 950|3 lt 1000 50 950"
ok "held lt: its total" "$(cat "$T/fakelt/s1_B/held_lt_total.txt")" 2850
out=$(cd "$T/root" && RUN_DIR=$(cygpath -w "$T/p") bash scripts/gate/streams_ab.sh --held-only "$(cygpath -w "$T/F.exe")" "$(cygpath -w "$T/fake")" B 1 < /dev/null 2>/dev/null)
ok "held-only: the salt line" "$(echo "$out" | grep '^salt 1 P:')" "salt 1 P: held $(cat "$T/fake/s1_B/held.txt"); held_lt 2850; failed 0"
out=$(cd "$T/root" && RUN_DIR=$(cygpath -w "$T/p2") bash scripts/gate/streams_ab.sh --held-only "$(cygpath -w "$T/F.exe")" "$(cygpath -w "$T/fake")" A 1 < /dev/null 2>/dev/null)
ok "held-only: a missing rules file fails the cell" "$(echo "$out" | grep -c '^salt 1 P: .*failed 1')" 1
rm "$T/root/crates/church-bv/data/held_lt.txt"
```
`test_gate.sh`'s `key` adds `$T/root/crates/church-bv/data/held_lt.txt` after the `hfiles` loop (the order `streams_ab.sh` hashes), and beside the "changed held-out laws miss" case: `echo 5 > .../held_lt.txt; ok "a changed lt file misses" "$(hitb envlt | grep -c reused)" 0; rm .../held_lt.txt`.

- [ ] **Step 2: No red run.** The suite takes 6.5-27 min, and each new case asserts a value the unchanged script cannot produce (no `held_lt_bands.txt`, no `salt 1 P:` line, the lt file outside the key); the two control-unchanged cases pass before and after (they guard against regressions). Step 4's run is the check.

- [ ] **Step 3: Implement** in `streams_ab.sh`
- `bands` and `held` as in Interfaces; `table` and the arm loop pass `'[0-9]+' held_bands.txt`.
- `arm()`: `g` joins its `local` list (:119); the `rm -f` line also removes `held_lt_bands.txt` and `held_lt_total.txt`; after the control loop, `g=0; for l in 1 2 3; do v=$(held "$exe" "$o/cold_streams_streams_${l}_none/rules.txt" "$o" $l lt held_lt_bands.txt); [ "$v" = x ] && f=1 || g=$((g + v)); done; echo $g > "$o/held_lt_total.txt"`. With no `held_lt.txt`, `bands lt` lists nothing and the wave writes 0 and no rows.
- `ARM_CACHE` key: `mapfile -t hf < <(bands '[0-9]+')`, then `"${hf[@]}" "$root/crates/church-bv/data/held_lt.txt"` (a missing file hashes as nothing).
- No new totals line: the salt, total and bands lines keep their text (`test_gate.sh`, `ablations.sh` and `arm_row.sh` parse them); the lt figures are read from the two files.
- Mode: before :14 (`a=$1; b=$2; shift 2`), `--held-only` sets `a=$2 src=$3 srcarm=$4` and shifts 4; before `table A ...`, in that mode run `held_only $s` per salt, print `streams_ab: <k> of <n> P cells failed`, and exit 1 if any failed. `held_only` is a top-level `held_only() {` ... `}` block (`test_gate.sh` sources functions by that shape):

```bash
held_only() { # <salt>: cell P, $a's held-out M under the rules of $src/s<salt>_$srcarm, no sweep and no table, into $RUN_DIR/s<salt>_P
  local s=$1 o="$RUN_DIR/s$1_P" l r v h=0 g=0 f=0
  rm -rf "$o"; mkdir -p "$o"
  for l in 1 2 3; do
    r="$src/s${s}_$srcarm/cold_streams_streams_${l}_none/rules.txt"
    [ -f "$r" ] || { f=1; continue; }
    v=$(held "$a" "$r" "$o" $l '[0-9]+' held_bands.txt); [ "$v" = x ] && f=1 || h=$((h + v))
    v=$(held "$a" "$r" "$o" $l lt held_lt_bands.txt); [ "$v" = x ] && f=1 || g=$((g + v))
  done
  echo $h > "$o/held.txt"; echo $g > "$o/held_lt_total.txt"; echo $f > "$o/failed"
  echo "salt $s P: held $h; held_lt $g; failed $f"
}
```
Header comment: name `--held-only`, `held_lt.txt`'s wave and its two files.

- [ ] **Step 4: Run the gate's tests**
Run: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name ltw-t7-green -Affinity CFF -Command "bash scripts/gate/test_gate.sh"`
Expected: `test_gate: 0 failed`, exit 0.

- [ ] **Step 5: Commit**
TOUR (:72 and the gate glossary entry :157): the gate also scores the lt held laws apart from the control bands, and its held-only cell scores one exe under another arm's rules. Run the guards.
```bash
git add scripts/gate/streams_ab.sh scripts/gate/test_gate.sh docs/TOUR.md
git commit -m "feat(gate): score held_lt.txt apart from the control bands; a held-only cell (P)"
```

### Task 8: Arm A

**Files:** the worktree's `docs/runs.md` (rows written by `run.ps1`).

- [ ] **Step 1: Build and freeze the stage-0 exe**

Run: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name ltw-build-a -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword cargo build --profile sweep -j 10 -p church-bv'"` (the fat-LTO profile the gate takes, README "cargo build --profile sweep"; stage 1's B uses the same profile), then `mkdir -p "$LOCALAPPDATA/claude-runs/tatic/ltw-exes" "$LOCALAPPDATA/claude-runs/tatic/arm-cache"` and copy `C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword/sweep/church-bv.exe` (the target dir, not the worktree's `target/`) to `"$LOCALAPPDATA/claude-runs/tatic/ltw-exes/a.exe"` (quoted: the path has a space), with `church-bv.exe.env` beside it as `a.exe.env` if the build dir has one (it normally has none). Record `git rev-parse HEAD` and `sha256sum a.exe`. The exe reads `data/` from this worktree (`CARGO_MANIFEST_DIR`), so the worktree stays until stage 1's gate has run; `streams_ab.sh`, `arm_env.sh` and `runs.exe` stay unchanged until then (spec, "Arm A").

- [ ] **Step 2: Run A**

Run: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name ltw-arm-a -Affinity CFF -MaxMemGB 24 -Command "bash -c 'JOBS=1 ARM_CACHE=C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/arm-cache bash scripts/gate/streams_ab.sh C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltw-exes/a.exe C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltw-exes/a.exe 1 2 3'"`
Expected: exit 0; each salt's second arm says `reused from` (`JOBS=1`: the second slot is a cache hit of the first, so A runs once per salt); last line `streams_ab: rules same in 9 of 9 loops; 0 of 6 arms failed`. Duration: about 15-25 min (three cold arms, one at a time, plus the held waves).

A panic in an arm from the first `table()` step, or from `Prover::holds` on a proposed rule with an `lt` below its root, is a finding, not a stop (spec, Stage 0 item 7): root-cause it, write a regression test, fix it once on `lt-word`, rebuild and refreeze `a.exe` (new hash; the cache key changes, so cached arms rerun), rerun, and note the panic and fix for the closing report. A fix that changes a shared function's contract (`table()`, `Prover::holds`) goes to the user as a Decide group before it is built. Only Task 5's `no size has 1000 kept lt laws` stops stage 0.

- [ ] **Step 3: Record**: the run's `run.json` headline, A's `held_lt` M per salt (`s<salt>_A/held_lt_total.txt`) and per loop (`held_lt_bands.txt`), the exe's commit, profile and hash, that the control-band M compares only within this branch (the 63-stream sequence moved the loops' windows), and that every cell is scored count-only (`CHECK_FAST=1`), so A's `held_lt` M is a ceiling on credit, not a proof count (spec, "Count-only credit"), as a short note in the worktree (`docs/runs.md` row's notes). Commit the row. Stage 0 is done; stage 1's plan comes next, on the user's go-ahead.
```bash
git add docs/runs.md
git commit -m "docs(runs): arm A of the lt-word spike"
```

## Left to the implementer

- Helper names and layout inside `held_lt.rs`; the exact wording of doc comments.
- Where `held_only` sits in `streams_ab.sh`, as long as it is a top-level block (the mode test itself precedes :14).


## Stage 1's, not stage 0's

- The lt straggler count is stage 1's (spec amended 2026-11-20: its definition now sits in stage 1's "Reported beside it"): nothing in stage 0 reads it, and its only use is the A/B comparison. The reader, and the check that A's arm dirs hold `RULEMINER straggler` lines (printed only when the mine is `loud`, `miner/laws.rs`), are written in the stage-1 plan against A's persisted run.
