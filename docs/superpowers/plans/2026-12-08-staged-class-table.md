---
status: done
---

> Executed 2026-12-08 with these departures (decisions v1, y1, z1): two tests that hold spellings were restated
> (Task 1); the key check became a rate over 30 fresh seeds, after the key learned again refuted as many merges as
> the baked one (Step 8); the key's until-dry stop rule landed first on the first-found table with its own gate, and
> the staged commits were rebased onto it, so arm A is 2c110299, not 9df707a5 (Task 4); run names are `stg-*` after
> the rebase; the whole-branch review's fixes are in the last commit (the sample holds displaced members, the key
> check's bound is 1 in 100,000). Results: the spec's "Outcome" line.

# The Staged Class Table Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** church-bv's class table spells each class by its least member under an order read off one declared operator
list, in the first stage of that list that reaches it. The table is then a function of the key and `STAGES` alone.
It lands only if the gate's two conditions hold under rules mined for each table.

**Tech Stack:** Rust (workspace crate `church-bv`); bash guards under `scripts/check/`; the counted gate
(`scripts/gate/streams_ab.sh`, `docs/runs/2026-12-06/scripts/m1gates.sh`, `tools/runs`); `~/.claude/runs/run.ps1`.

**Spec:** `docs/superpowers/specs/2026-12-08-staged-class-table-design.md`. Its decisions p1 (one list) and q1 (the gate
rule) are settled.

## Global Constraints

- Spec "Goals, non-goals" bind. The ninth row, the `lt` sort and the search for the best list are out of scope.
- **Line endings and edits.**
  - Tracked text is CRLF in the work tree (`core.autocrlf=true`). `.sh` files are LF (`.gitattributes`), and new files
    are LF.
  - Change files with the Edit tool only. Never use `sed -i` or `cargo fmt` (it reflows lines nobody touched).
  - A multi-line text in a CRLF file (`PARKED.md` and the like): Read the lines, then Edit with the exact text read,
    never an old-string copied from this plan.
- **Precondition, checked at Task 1 Step 0.** `git status --short` shows nothing but `docs/runs.md` (the wrapper
  writes its `staged-` rows there; Task 5 commits them) and, in Task 1, this plan file. The code equals the arm-A
  commit `9df707a5` (main at planning; HEAD was ad12a012, branch `dec-o`):
  `git diff --stat 9df707a5 HEAD -- crates Cargo.toml Cargo.lock scripts tools` prints nothing.
- **No shell variable survives between steps** (each Bash call is a fresh shell). A step that needs a path or a raw
  dir computes it in its own command: the exes dir is `$LOCALAPPDATA/claude-runs/tatic/staged-exes`, A's tree is
  `$LOCALAPPDATA/cargo-targets/tatic-staged-a-src`, and a run's raw dir is
  `ls -dt "$LOCALAPPDATA/claude-runs/tatic/"*<run name> | head -1`.
- **The wrapper.** Every cargo run over about a minute goes through it: pinned, memory-capped (12 GB unless a step says
  otherwise), in this plan's own target dir. The form, from bash at this worktree's root:
  `export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-staged"; powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name staged-<step> -Affinity CFF -Command "<cmd>"`.
  - Below, "run (wrapper) `-Name X`: `<cmd>`" means exactly this form.
  - Read the result from the wrapper's printed headline, or from `run.json`'s `headline` and `out.log` in the raw dir.
  - A run longer than the Bash tool's 10 minutes is launched with `run_in_background` and waited on, never polled.
- **The edit loop** runs the targeted tests each task names, at the default test profile (`opt-level = 1`). The
  whole church-bv suite runs in Tasks 1 (lib) and 3; the gate only in Task 4. The ignored regeneration and pin runs
  use `--profile sweep`, as runs `2026-12-08-m2-regen-held` and `2026-12-07-d1-nine-key` did.
- **Red between commits** (Plan decision: the held files carry the key file's hash, so no order keeps every commit
  green). From Task 1's commit until Task 3's, the held-file readers, the pins and the corpus counts are red; each
  task names its own expected failures, and a failure outside them is a STOP.
- **Re-pin rule.** A failing count or digest pin gets its new value from the assert's left side, and its comment says
  "staged table (2026-12-08)". A failing property test (an order, a fixpoint, a sample pair, a parse, a proof) is
  never re-pinned: stop, use superpowers:systematic-debugging, and report. The size-5 spellings are a property: they
  were derived by hand from the rule, and a mismatch is a stop too.
- **Checks and commits.** Before each commit run `bash scripts/check/all.sh`; it must print `all: ok`. Commits are
  small and topical, with explicit pathspecs (check `git diff --stat -- <paths>` first), end with the attribution
  lines the session gives, and never use `git add -A`. Never push, tag or merge.
- **No compatibility shims.** The first-found build is deleted, not kept behind a switch. Arm A of the gate is built
  from `9df707a5`.

## Review Focus

Reviewers check these tests against the spec's Goals.

1. Enumeration order cannot change the table: `the_table_is_the_same_under_any_enumeration_order` and its falsifier (Task 1).
2. The order on terms: `the_term_order_is_size_then_head_then_operands` (Task 1).
3. Stage precedence, operand replacement, `shr1` last: `the_size_5_table_maps_terms_to_their_representatives`, `representatives_are_fixpoints_below_the_root` (Task 1).
4. The merge sample pairs a member with its final representative: the sample loop of the size-5 test; against the real key, the `KEY_CHECK` step (Task 1).
5. Stale data cannot be read: `a_key_with_another_header_names_the_regeneration` (Task 1), `held_files_match_the_key` (Task 2), `the_full_table_is_pinned` (Task 3).
6. Spec goal 2 (an appended stage leaves existing representatives) holds by construction; no test pins it.

## End-state fit

| Change | Target location | Replaces | Deletes |
|---|---|---|---|
| The declared list | `crates/church-bv/src/classes.rs#STAGES` | `OPS` (enumeration order) and decision 7's parse preference | `OPS` |
| The order on terms | `classes.rs#term_order` (private) | first-found (the loops' order) | nothing else |
| One stage's least members, the merge sample | `classes.rs#least` (private fn): the value columns, `zip`, the per-size enumeration and the reservoir move here from `build` | the body of `Classes::build` | the `Machine::parse` test at a merge, `moved`, `subst`, the sample fix-up from `moved` |
| The stage loop | `classes.rs#Classes::build_ordered` (private); `Classes::build` calls it with `STAGES.concat()` | `Classes::build`'s single pass | `BuildStats` (the build's time and the `lt` count move to `Classes::get`'s `CLASSES` line) |
| Key header | `classes.rs#Key::header` (`OP_INFO` order filtered by `STAGES`); `crates/church-bv/data/class_key.txt` line 1 | the header in `OPS` order | nothing |
| Key check | `classes/tests.rs#regenerate_key`, a mode switched by env `KEY_CHECK=1` | nothing | the `merges` and `displaced` reads |

Everything else (data, pins, docs, findings, gate scripts) is in the tasks' Files lists. Nothing is added outside
`classes.rs` and its tests except data, pins and docs. `scripts/check/op_site_allowlist.txt` stays as it is (Plan
decision: it holds `<count> <path>` rows and names no list). Its `classes.rs` count stays 2: the deleted code holds no
counted site, and the new code adds none (`o == LT` and `Node::Op(o, ..)` with a variable are not counted).

---

### Task 1: The staged build replaces first-found

**Files:**
- Modify: `crates/church-bv/src/classes.rs`, `crates/church-bv/src/classes/tests.rs`, `crates/church-bv/data/class_key.txt` (line 1 only; the whole file only if the key check refutes)
- Modify (docs): `docs/TOUR.md`, `CLAUDE.md`, `docs/learned-vs-fixed.md`, `docs/superpowers/specs/2026-12-06-operator-rows-design.md`, `docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md`, `PARKED.md`
- Modify (front matter): this plan and the spec, `status: active`

**Interfaces (produces):**
- `pub const STAGES: [&[usize]; 3] = [&[AND, OR, XOR, SHL1], &[ADD, SUB, LT], &[SHR1]];`
- `fn term_order(a: Term, b: Term) -> std::cmp::Ordering`
- `fn least(key: &Key, size: usize, ops: &[usize], descending: bool, sample_n: usize, seed: u128) -> (hashbrown::HashMap<(u64, u64), Term>, Vec<(Term, (u64, u64))>)`
- `impl Classes { fn build_ordered(key: &Key, size: usize, sample_n: usize, seed: u128, meet: &[usize], descending: bool) -> (Classes, Vec<(Term, Term)>) }`
- `impl Classes { pub fn build(key: &Key, size: usize, sample_n: usize, seed: u128) -> (Classes, Vec<(Term, Term)>) }`, replacing `-> (Classes, BuildStats)`

Plan decision (spec against code): the spec puts the stage loop "in `Classes::build`", with the enumeration order as an
argument of the private builder. But the guard has to vary the order of the whole staged build, and `get`
(the one production caller of `build`) should not name an order. So the loop lives in `build_ordered`, and `build` is a
one-line call with `STAGES.concat()` and `false`.

- [ ] **Step 0: Precondition.**
  - Check the Global precondition, both commands.
  - Set `status: active` in the front matter of this plan and of the spec.
- [ ] **Step 1: Write the failing tests** in `crates/church-bv/src/classes/tests.rs`: add these two, and replace the
  body and doc of the size-5 test.

```rust
/// The table's order on terms (spec "The rule"): size first; then the head, a leaf below an operator, leaves x, y, z,
/// 0, -1, operators by their place in `STAGES` flattened; then the operands left to right.
#[test]
fn the_term_order_is_size_then_head_then_operands() {
    use std::cmp::Ordering::*;
    let o = |a: &str, b: &str| term_order(parse_term(a), parse_term(b));
    for w in ["x", "y", "z", "0", "-1"].windows(2) {
        assert_eq!(o(w[0], w[1]), Less, "{} before {}", w[0], w[1]);
    }
    let heads = ["and(x, y)", "or(x, y)", "xor(x, y)", "shl1(x, 0)", "add(x, y)", "sub(x, y)", "lt(x, y)", "shr1(x, 0)"];
    for w in heads.windows(2) {
        assert_eq!((o(w[0], w[1]), o(w[1], w[0])), (Less, Greater), "{} before {}", w[0], w[1]);
    }
    assert_eq!(o("-1", "and(x, y)"), Less, "size first");
    assert_eq!(o("shr1(x, 0)", "and(and(x, y), z)"), Less, "size before the head");
    assert_eq!(o("xor(x, -1)", "xor(-1, x)"), Less, "operands left to right");
    assert_eq!(o("and(x, and(y, z))", "and(and(x, y), z)"), Less, "the first operand by its size");
    assert_eq!(o("add(and(x, y), z)", "add(add(x, y), z)"), Less, "a smaller subterm makes a smaller term");
    assert_eq!(o("sub(x, y)", "sub(x, y)"), Equal);
}

/// The table is a function of the key and `STAGES` alone (spec "Goals"): built to size 7 with the operators met in
/// reverse, with `sub` and `xor` exchanged, and with the operand sizes descending, it has the classes and spellings of
/// the list's own order.
#[test]
fn the_table_is_the_same_under_any_enumeration_order() {
    let key = Key::parse(KEY_FILE).unwrap();
    let at = |meet: &[usize], descending: bool| {
        let (c, _) = Classes::build_ordered(&key, 7, 0, 0, meet, descending);
        (c.len(), c.fingerprint())
    };
    let list = STAGES.concat();
    let base = at(&list, false);
    let reversed: Vec<usize> = list.iter().rev().copied().collect();
    let swapped: Vec<usize> = list.iter().map(|&o| if o == SUB { XOR } else if o == XOR { SUB } else { o }).collect();
    for (name, meet, descending) in [("reversed", reversed, false), ("sub and xor exchanged", swapped, false), ("sizes descending", list.clone(), true)] {
        assert_eq!(at(&meet, descending), base, "{name}");
    }
}
```

  The size-5 test keeps its name and its three `rep` assertions. Its doc and body become the following; the merge
  sample (a member paired with its class's representative, never a term with itself) is asserted by the closing loop.

```rust
/// Built from the key file to size 5 (the staged rule, docs/superpowers/specs/2026-12-08-staged-class-table-design.md):
/// padding maps to its leaf, value-equal two-leaf nodes share a representative, a unary operator's ignored operand
/// becomes `0`, a class the gates and `shl1` reach keeps their spelling (`add(x, x)` is `shl1(x, 0)`), and an `lt` class
/// (the arithmetic stage reaches it) holds the representative of its operand's class, which the first stage spells at
/// size 5 (`1` is `xor(-1, shl1(-1, 0))`), so the representative passes the size the table was built to. The merge
/// sample pairs a member with its class's representative, never a term with itself.
#[test]
fn the_size_5_table_maps_terms_to_their_representatives() {
    let (c, sample) = Classes::build(&Key::parse(KEY_FILE).unwrap(), 5, 200, 1);
    let n = |s: &str| c.canonical(&parse_term(s)).show();
    assert_eq!(n("sub(y, y)"), "0");
    assert_eq!(n("add(x, 0)"), "x");
    assert_eq!(n("sub(-1, x)"), "xor(x, -1)");
    assert_eq!(n("xor(x, -1)"), "xor(x, -1)");
    assert_eq!(n("shr1(x, y)"), "shr1(x, 0)");
    assert_eq!(n("add(x, x)"), "shl1(x, 0)");
    assert_eq!(n("sub(0, -1)"), "xor(-1, shl1(-1, 0))");
    assert_eq!(n("lt(0, shr1(x, 0))"), "lt(xor(-1, shl1(-1, 0)), x)");
    // keep the existing `rep` closure and its three assertions here, unchanged
    assert!(!sample.is_empty() && sample.len() <= 200, "{}", sample.len());
    for (u, r) in &sample {
        assert_ne!(u, r);
        assert_eq!(c.lookup(u), Some(*r), "{} -> {}", u.show(), r.show());
    }
}
```

  Also edit the existing tests:
  - `a_key_with_another_header_names_the_regeneration`: `replacen(" lt size", " size", 1)` becomes
    `replacen(" shr1 size", " size", 1)`. The new header ends `... lt shl1 shr1 size 9`.
  - `representatives_are_fixpoints_below_the_root`: its doc ends after "replaces"; drop the "displaced representative
    included (...)" clause.
  - `the_full_table_is_pinned`: the body becomes
    `let (c, _) = Classes::build(&Key::parse(KEY_FILE).unwrap(), SIZE, 0, 0); assert_eq!((c.len(), c.fingerprint()), (341866, 0xf4a0_09b6_0ecc_8d91));`.
    The doc says "its class count and a fingerprint of its representatives". The fingerprint is re-pinned in Task 3.
  - `regenerate_key` (the `KEY_CHECK` mode): `let check = std::env::var("KEY_CHECK").is_ok_and(|v| v == "1");` the
    start is `Key::parse(KEY_FILE).unwrap()` when `check` and `Key::start()` otherwise, with 1 round when `check` and
    30 otherwise. Each round takes `let t0 = std::time::Instant::now();` before `Classes::build(&key, SIZE, 20000, ..)`,
    which now returns `(c, sample)`. The `ROUND` line becomes
    `"ROUND {round}: key {} inputs, {} classes, refuted {refuted} of {}, added {}, build {} ms"` with
    `key.len(), c.len(), sample.len(), added.len(), t0.elapsed().as_millis()`. On `refuted == 0`: write the file only
    when not `check` (print `WROTE` as today), else print `KEY HOLDS: no sampled merge refuted`; then return. The final
    panic reads, when `check`, `"the baked key refutes {refuted} of {} sampled merges; learn it again with regenerate_key"`
    (carry `refuted` and the sample length out of the loop), else the existing text. Its doc gains: "With env
    `KEY_CHECK=1`: one round from the baked key that writes nothing, after a change that keeps the key's inputs (the
    staged table, 2026-12-08)."
  - A table mismatch at size 5 is a stop: report the got values with the spec's rule.
- [ ] **Step 2: Implement** in `crates/church-bv/src/classes.rs`. The tests of Step 1 are the oracle.
  - **The module doc** (lines 3-5): "A class's representative is its least member under `term_order` in the first
    stage of `STAGES` that reaches it, with that member's operands replaced by their classes' representatives
    (docs/superpowers/specs/2026-12-08-staged-class-table-design.md, which replaces decision 7)". Keep the rest.
  - **`OPS`**: replaced by `STAGES` with the doc
    `/// The operators the table enumerates, in stages; its flattening is the head precedence. `shl1` and `shr1` are unary, enumerated with the second operand `0`.`
  - **`Key::header`**:
    `let ops: Vec<&str> = (0..OP_INFO.len()).filter(|o| STAGES.iter().any(|s| s.contains(o))).map(|o| OP_INFO[o].name).collect(); format!("ops {} size {SIZE}", ops.join(" "))`.
    Its doc: "its operator set in `OP_INFO` order (regrouping stages never invalidates a key; the held files'
    fingerprint names the spelling) and its size".
  - **`class_key.txt`, line 1** (Edit tool, keep CRLF): `ops add and or xor sub lt shl1 shr1 size 9`. No other line.
  - **`term_order`**, after `STAGES`: `fn term_order(a: Term, b: Term) -> std::cmp::Ordering`, with the doc line of
    Step 1's test. It leaves rank x, y, z, 0, -1 (a variable past z by its index, below 0), operators by their place in
    the flattened `STAGES`. Step 1's test is the oracle.
  - **`least`**: "One stage's table: the terms to `size` over `ops` (a shift's second operand `0`, `lt` never an
    operand), each class keeping its least member under `term_order`. Each size's list is final before the next is
    built, so the result depends on neither the order of `ops` nor the order of the operand sizes (`descending`). With
    `sample_n` > 0, it also returns a reservoir sample (`seed` drives it) of the merges, as (member, its class's key)."
    Approach: the spike's `build_least` (`docs/superpowers/spikes/2026-12-08-staged-table-one-list.patch`), with the
    value setup moved over unchanged from today's `build`; the reservoir is today's LCG and slot rule, counting merges.
  - **`build_ordered`**: "The table in stages (`STAGES`), each stage's operators met in `meet`'s order and its operand
    sizes ascending or `descending`. A class's representative is its least member in the first stage that reaches it,
    with that member's operands replaced by their classes' representatives (it may pass `size`). The sample is the last
    stage's merges, each as (member, its class's representative), with a pair of one term left out." Approach: the
    spike's `build_staged` over `STAGES`. It differs from the spike in: `sample_n` and `seed` go to `least` on the last
    stage only (`0` before it); the sample is `pairs.into_iter().map(|(u, h)| (u, fin[&h])).filter(|(u, r)| u != r)`;
    `descending` and `meet` are arguments; the memos are built as today.
  - **`build`**: `Classes::build_ordered(key, size, sample_n, seed, &STAGES.concat(), false)`. Its doc names the sample.
  - **`get`**: take `let t0 = std::time::Instant::now();` before the build and
    `let lts = c.map.values().filter(|r| match *r.node() { Node::Op(o, ..) => o == LT, _ => false }).count();` after
    it; keep the `CLASSES` line's text and fields, with `lts` and `t0.elapsed().as_millis()`. Plan decision: `match`
    with a variable, not `matches!(.., Node::Op(LT, ..))`, so `op_site_check`'s count for `classes.rs` stays 2.
  - **Delete**: `BuildStats` and its doc; the old body of `build` (the `Machine::parse` test at a merge, `moved`,
    `subst`, the sample fix-up and its comments); `OPS`.
- [ ] **Step 3: Run to see them pass.** Run (wrapper) `-Name staged-t1`:
  `cargo test -j 10 -p church-bv --lib -- the_term_order the_table_is_the_same the_size_5_table a_key_ representatives_are_fixpoints the_fingerprint_changes lookup_includes`
  (`representatives_are_fixpoints_below_the_root` builds the full table). Expected: all pass. A size-5 mismatch: stop
  and report.
- [ ] **Step 4: Falsify the guard.**
  - In `least`, change the condition that lets a member replace `*rep` to `false && term_order(term, *rep) == Less`.
    Run (wrapper) `-Name staged-falsify`: `cargo test -j 10 -p church-bv --lib -- the_table_is_the_same`. Expected: FAIL on at least one of the three
    orders. If it passes with the first-found builder, the guard is too weak at size 7: stop and report.
  - Restore the condition, check `git diff -- crates/church-bv/src/classes.rs` has no `false &&`, and run it again
    (wrapper, `-Name staged-falsify2`). Expected: pass.
- [ ] **Step 5: The unfiltered lib run.** Run (wrapper) `-Name staged-lib`: `cargo test -j 10 -p church-bv --lib`
  (no filter; the ignored tests stay out). List every failure.
  - A failure of a count or digest pin or a held-file reader is on the red list: `held_files_match_the_key` and the
    other readers of the held headers, `the_held_lt_file_reads`, `the_full_table_is_pinned`, `small_streams_are_pinned`,
    the two corpus count pins, any test that loads `held_laws`.
  - Any other failure is a STOP: report the test, its assertion and the observed values to the user and wait, because
    relaxing a property of the table is the user's decision. Expected candidates: `an_lt_word_under_a_bitwise_operator_is_measured`
    (`corpus.rs`) and `a_mined_rule_steps_an_lt_root_to_a_word` (`rewrite/lt_word_tests.rs`); both read the spelling of
    the constant 1 (the old `sub(0, -1)`, now two operators). Do not decide them here.
- [ ] **Step 6: Docs**, in this commit. Update what the spec's "End-state fit" ("Docs in the same commits") lists:
  - `classes.rs`'s module doc (done in Step 2); `docs/TOUR.md` "Class table" (the representative is the least member
    under a declared order in the first stage of `STAGES` that reaches it), then `bash scripts/check/tour_check.sh`;
    the `CLAUDE.md` op-site line (`classes.rs#OPS` becomes `classes.rs#STAGES`); `docs/learned-vs-fixed.md` row 23
    ("the smallest term of each class of equal values, by enumeration" becomes the declared order and stage; line 48 is
    history).
  - `docs/superpowers/specs/2026-12-06-operator-rows-design.md`: its `OPS` mentions become `STAGES`; its "In the
    table" paragraph says a new last stage leaves every existing representative as it is (it no longer says `xnor`
    becomes the normal form: that was measured under the first-found table), and the line that says "`OPS` and the key
    regenerated" names a new last stage of `STAGES` and the key's header.
  - Decision 7 of `docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md`: a one-line "Superseded
    2026-12-08" pointer at the start, linking the staged spec and saying the displacement is deleted.
  - `PARKED.md`: the entry that names `classes::OPS: [usize; 8]` now names `classes::STAGES`; the order-sensitivity
    entry ("The class table's spelling depends on the order of enumeration (h3, l1)") gets Status "held for its gate
    (`docs/superpowers/plans/2026-12-08-staged-class-table.md`, Task 4)". Read "The class table's `lt` sort, and table
    steps over a nested `lt`" and change it only if a sentence is now false, saying which.
  - Then run
    `git grep -n -i "displac\|classes.rs#OPS\|classes::OPS\|BuildStats" -- ':!docs/tier-cycle' ':!docs/runs*' ':!docs/superpowers/spikes' ':!docs/superpowers/plans' ':!docs/superpowers/specs/2026-12-08-staged-class-table-design.md'`.
    Expected left: `miner/candidates.rs:91` (another sense of "displace"), the `done` specs' history
    (`2026-10-31-belief-layer-design.md`, `2026-10-22-...` outside decision 7, `2026-10-04-...`), and `PARKED.md`'s
    shr1 entry (Task 3) and order-sensitivity entry (Task 5). Anything else is stale: fix it.
- [ ] **Step 7: Commit.** Run `bash scripts/check/all.sh`, then
  `git add crates/church-bv/src/classes.rs crates/church-bv/src/classes/tests.rs crates/church-bv/data/class_key.txt docs/TOUR.md CLAUDE.md docs/learned-vs-fixed.md docs/superpowers/specs/2026-12-06-operator-rows-design.md docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md docs/superpowers/specs/2026-12-08-staged-class-table-design.md docs/superpowers/plans/2026-12-08-staged-class-table.md PARKED.md` and commit with
  `git commit -m "staged t1: the class table spelled by its least member in the first stage of STAGES that reaches it; the displacement, OPS and BuildStats deleted; the key header in OP_INFO order"`.
- [ ] **Step 8: The key check.**
  - Run (wrapper) `-Name staged-key-check`, after `export KEY_CHECK=1` in the same command:
    `cargo test --profile sweep -j 10 -p church-bv --lib classes::regenerate_key -- --exact --ignored --nocapture`.
    Expected: under 10 minutes (a fat-LTO build of about 5 minutes, then one round: a full build plus 20000
    refutations). `out.log` has `ROUND 0: key <n> inputs, 341866 classes, refuted 0 of <m>, added 0, ...` and
    `KEY HOLDS`; the headline is "cargo test: 1 passed, 0 failed".
  - If the class count is not 341866: stop and report (the spike built the same partition under this key).
  - If a merge is refuted (the panic "the baked key refutes ..."): run (wrapper) `-Name staged-key` the same command
    without `KEY_CHECK` (it starts from `Key::start()` and writes `class_key.txt`; about 25 to 60 minutes, so
    `run_in_background`), then `staged-key-check` again (expected: it holds), and commit the new key on its own after
    `bash scripts/check/all.sh`: `git add crates/church-bv/data/class_key.txt`, then
    `git commit -m "staged t1: class_key.txt learned again under the staged table (<rounds> rounds, <n> inputs; the baked key refuted <k> of <m> sampled merges)"`.
    The count may then differ from 341866; record it for Task 5.

Model: sonnet (open implementation inside fixed signatures, a falsifier, doc edits).

### Task 2: Regenerate the held-out files

**Files:**
- Modify (generated): `crates/church-bv/data/held_11.txt`, `held_13.txt`, `held_15.txt`, `held_17.txt`, `held_lt.txt`

**Interfaces:**
- Consumes: `classes::regenerate_held`, `held_lt::regenerate_held_lt` (existing ignored tests); the table and key from Task 1.
- Produces: held files whose headers carry the new key file hash and the staged table's fingerprint.

- [ ] **Step 1: Run the failing reader.** Run (wrapper) `-Name staged-read1`: `cargo test -j 10 -p church-bv --lib -- held_files_match_the_key the_held_lt_file_reads`.
  Expected: FAIL; the error names `classes::regenerate_held` or `held_lt::regenerate_held_lt`.
- [ ] **Step 2: Regenerate**, the four files first, then `held_lt.txt`, as two wrapper runs (the second rebuilds with the
  new files baked in by `include_str!`; the two commands of run `2026-12-08-m2-regen-held`, run separately so that no
  `-Command` nests quotes).
  - **Step 2a.** Run (wrapper) `-Name staged-regen-held`:
    `cargo test --profile sweep -j 10 -p church-bv --lib classes::regenerate_held -- --exact --ignored --nocapture`.
    Expected: about 5 to 8 minutes with the build; exit 0; headline "cargo test: 1 passed, 0 failed (1 binaries)";
    `out.log` has four lines `HELD <band>: 1000 of ...`, for bands 11, 13, 15 and 17.
  - **Step 2b.** Run (wrapper), adding `-MaxMemGB 16` (held_lt's own instruction, `held_lt.rs#REGENERATE_HELD_LT`),
    `-Name staged-regen-held-lt`:
    `cargo test --profile sweep -j 10 -p church-bv --lib held_lt::regenerate_held_lt -- --exact --ignored --nocapture`.
    Expected: about 5 to 8 minutes with the relink; exit 0; the same headline.
  - If either exit is not 0, or `run.json` says "memory cap hit": stop and report the headline and the first error
    line of `out.log`.
- [ ] **Step 3: Check the change.** `git diff --stat -- crates/church-bv/data/` lists exactly the five files above;
  `class_key.txt` must not be listed.
- [ ] **Step 4: Run the readers to see them pass.** Run (wrapper) `-Name staged-read2`:
  `cargo test -j 10 -p church-bv --lib -- held_files_match_the_key the_held_lt_file_reads held_bands_take_the_fewest_growths held_files_are_the_bands held_text_round_trips`.
  Expected: all pass.
- [ ] **Step 5: Commit.** Run `bash scripts/check/all.sh`, then
  `git add crates/church-bv/data/held_11.txt crates/church-bv/data/held_13.txt crates/church-bv/data/held_15.txt crates/church-bv/data/held_17.txt crates/church-bv/data/held_lt.txt` and
  `git commit -m "staged t2: the held-out files and held_lt.txt drawn again from the staged table (run <id>)"`.

Change nothing beyond this. Report every deviation, the run id, and the five `HELD`/summary lines.

Model: haiku (literal commands, each checked by a command).

### Task 3: The pins and the suite

**Files:**
- Modify: `crates/church-bv/src/classes/tests.rs` (`the_full_table_is_pinned`), `crates/church-bv/src/streams.rs`
  (pinned tuples), `crates/church-bv/src/corpus.rs` (two pinned tuples and their comment), `PARKED.md` (the shr1-prover entry)

**Interfaces:**
- Consumes: the regenerated data (Task 2).
- Produces: a green church-bv suite, the table and stream digests at the staged table, and `held_out_replacements_prove` passing.

- [ ] **Step 1: Run the suite to see what fails.** Run (wrapper) `-Name staged-suite1`: `cargo test -j 10 -p church-bv --tests`.
  - Expected failures, and only these: `the_full_table_is_pinned`, `small_streams_are_pinned`,
    `the_hand_written_corpus_reproduces_the_probe_counts`, `the_souper_corpus_reproduces_its_source_counts`, and any
    test asserting a stream digest or a count drawn through the table.
  - For a failure outside this list, apply the re-pin rule. A property test stops the task.
- [ ] **Step 2: The ignored stream pins.** Run (wrapper) `-Name staged-streams`:
  `cargo test --profile sweep -j 10 -p church-bv --lib stream_sequences_are_pinned -- --ignored --nocapture` (the filter
  matches both `stream_sequences_are_pinned` and `_at_salt_0`). Expected: about 5 to 8 minutes with the build. Read the
  four `PINNED salt <s>, <levels> growths: <n> laws, digest 0x...` lines from `out.log`.
- [ ] **Step 3: Re-pin.**
  - `classes/tests.rs`: `the_full_table_is_pinned`'s left side from Step 1, in the `0x____` grouping the file uses,
    and a doc line "Re-pinned for the staged table (2026-12-08, run `<id>`)".
  - `streams.rs`: `small_streams_are_pinned`'s six tuples, from Step 1's left side; `stream_sequences_are_pinned`'s and
    `_at_salt_0`'s `(levels, n, digest)`, from Step 2's lines; one comment line above each `pinned`: "staged table
    (2026-12-08, run `<id>`)".
  - `corpus.rs`: the two tuples, from Step 1's left side. The comment "the 2026-10-31 probe: ..." gets a second line,
    "staged table (2026-12-08): <before> operators, the table leaves <table> and changes <changed>".
- [ ] **Step 4: The kernel proofs** (the spec's precondition for the gate). Run (wrapper) `-Name staged-held-prove`,
  launched with `run_in_background`:
  `cargo test --profile sweep -j 10 -p church-bv --lib classes::held_out_replacements_prove -- --exact --ignored --nocapture`.
  - Expected: "1 passed". No row records its duration: state it from the build plus the run once it ends, with a
    90-minute deadline.
  - If it fails: stop and report the first unproved replacement in `out.log`; the gate does not run. The spec's "Not
    verified" names 30 word classes now unparsed, a likely cause (inference).
- [ ] **Step 5: Run the suite to see it pass.** Run (wrapper) `-Name staged-suite2`: `cargo test -j 10 -p church-bv --tests`.
  Expected: exit 0, "cargo test: N passed, 0 failed". Also run `bash scripts/check/all.sh --tests`.
- [ ] **Step 6: `PARKED.md`, "A prover that knows what `shr1` means"** (only after Step 4 passes). Read its lines,
  then Edit with the exact text read: the sentence that points at decision 7 as the end state of the representative
  choice becomes "The class table's representative choice no longer asks the prover: since 2026-12-08 it is the staged
  rule (`docs/superpowers/specs/2026-12-08-staged-class-table-design.md`)."; the clause that the parse-first
  representatives already prove every held-out replacement becomes "the staged table's representatives prove every
  held-out replacement (run `<staged-held-prove id>`)".
- [ ] **Step 7: Commit.** Run `bash scripts/check/all.sh`, then
  `git add crates/church-bv/src/classes/tests.rs crates/church-bv/src/streams.rs crates/church-bv/src/corpus.rs PARKED.md` and
  `git commit -m "staged t3: the table, stream digests and corpus counts re-pinned for the staged table; every held-out replacement proves (run <id>); suite green"`.
  This commit is arm B.

Model: sonnet (re-pin judgement, a kernel-proof stop).

### Task 4: The gate

**Files:**
- Create: docs/runs/2026-12-08/scripts/staged_cross.sh (LF, a header comment in the first four lines)

**Interfaces (consumes):**
- `docs/runs/2026-12-06/scripts/m1gates.sh <dir of A.exe A2.exe B.exe> <salts>`. It writes `$RUN_DIR/{aa,ab}/`,
  `aa.log`, `ab.log`, `summary.txt` and `headline.txt`. `ab.log` has per salt a line `salt s: M A .. B ..; held A .. B ..; ...`
  (the control bands' summed M) and per arm `total <arm>: M ..; held ..; ... job cpu ..`; `summary.txt`'s ab section
  ends `held_lt A .. B ..`.
- `scripts/gate/streams_ab.sh --held-only <exe> <source run dir> <arm> <salts>`, run from A's tree. Its log has per
  salt `salt s P: held X; held_lt Y; failed F` and ends `streams_ab: <n> of 3 P cells failed`.
- `table_<arm>/held_bands.txt` has rows `label band laws free M`; label `none` is the table alone.

Plan decisions:
- **The verdict is arithmetic on printed numbers**, no script. Per tree and arm, `held` is the sum over salts of the
  `held` values (B's tree: `ab.log`'s salt lines; A's tree: the cross logs' `salt s P` lines), `held_lt` the sum of
  the `held_lt` values (B's tree: `summary.txt`'s ab `held_lt` line; A's: the cross logs). With `G` and `X` the
  control sums on B's and A's tree: condition 1 is `TB <= TA` where `T = G + G_lt + X + X_lt`; condition 2 is
  `100 G_B <= 105 G_A` and `100 X_B <= 105 X_A`. Summed is the form condition 1 uses, and per-band M at 1000 laws a
  band is noisy.
- **`held_lt` is expected equal for A and B.** The gate does not set `LT_ON_TOP` (the sweep recipe's one home is
  `scripts/gate/arm_env.sh`, and changing it is outside this plan), so the term is about 968 a loop under both arms
  (spec "Not verified", first bullet). Condition 1 is reported with and without the `held_lt` terms
  (`G_B + X_B <= G_A + X_A`). The findings (Task 5) state the per-arm `held_lt` values; a difference between arms is
  reported as unexpected.
- **Table-alone M** is reported from B's tree only (`--held-only` has no table cell): the sum of column 5 of the rows
  labelled `none` in `ab/table_<arm>/held_bands.txt`.
- **`runs.exe` in A's tree** is this worktree's copy: `tools/runs` is identical at `9df707a5` and HEAD (Step 4 checks).

- [ ] **Step 1: Preconditions.**
  - Task 3's commit is HEAD, and `git status --short` shows nothing but `docs/runs.md`.
  - LONG_RUNS.md's preflight: no orphans of this plan (`Get-Process cargo, church-bv, runs, rustc`), at least 15 GB
    free on C: (under 5, stop and report), at least 22 GB `FreePhysicalMemory` (the gate runs `JOBS=2` of 12 GB arms
    under a 20 GB cap), no live exclusive CPU lease. This gate is counted, not timed, so it takes no lease.
- [ ] **Step 2: Write `docs/runs/2026-12-08/scripts/staged_cross.sh`** (LF):

```bash
#!/bin/bash
# staged gate, cross half (2026-12-08; plan docs/superpowers/plans/2026-12-08-staged-class-table.md, Task 4): each arm's
# rules from the gate run's ab dir scored on A's held files, from A's tree, each arm under its own exe (--held-only).
# Usage under run.ps1: staged_cross.sh <A tree> <gate run dir> <dir of A.exe B.exe>; writes $RUN_DIR/{A,B}/s<salt>_P.
set -o pipefail
asrc="$(cygpath -u "$1")"; gate="$(cygpath -u "$2")"; X="$(cygpath -u "$3")"; base="$RUN_DIR"; rc=0
[ -x "$asrc/tools/runs/target/release/runs.exe" ] || { echo "runs.exe missing in $asrc"; exit 1; }
for arm in A B; do
  mkdir -p "$base/$arm"
  RUN_DIR="$base/$arm" ARM_MB=12288 bash "$asrc/scripts/gate/streams_ab.sh" --held-only "$(cygpath -d "$X/$arm.exe")" "$gate/ab" $arm 1 2 3 > "$base/$arm.log" 2>&1 || rc=1
done
echo "cross: A $(tail -1 "$base/A.log"); B $(tail -1 "$base/B.log")" > "$base/headline.txt"
exit $rc
```

  - Run `bash scripts/check/all.sh` (`script_header_check` and `path_cite_check` see the script), then
    `git add docs/runs/2026-12-08/scripts/staged_cross.sh` and `git commit -m "staged t4: the gate's cross half"`.
- [ ] **Step 3: Build A and B** (`cargo build --profile sweep`, fat LTO, about 5 minutes each; run
  `2026-12-08-n1-three-build` took 4m37s). Launch both from this worktree, one after the other, so the wrapper writes its rows here.
  - **Build A.** First create A's tree: `git worktree add --detach "$LOCALAPPDATA/cargo-targets/tatic-staged-a-src" 9df707a5`.
    Then run (wrapper) with `CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-staged-a"`, `-MaxMemGB 20`,
    `-Name staged-build-a`, in the same command computing
    `ASRC_D=$(cygpath -d "$LOCALAPPDATA/cargo-targets/tatic-staged-a-src")`:
    `cargo build --profile sweep -j 10 -p church-bv --manifest-path $ASRC_D\\Cargo.toml`.
  - **Build B.** Run (wrapper) with `CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-staged-b"`, `-MaxMemGB 20`,
    `-Name staged-build-b`: `cargo build --profile sweep -j 10 -p church-bv`.
  - Each must exit 0. Check `peak_commit_mb` in its `run.json`.
- [ ] **Step 4: Place the exes and `runs.exe`.**
  - `mkdir -p "$LOCALAPPDATA/claude-runs/tatic/staged-exes"`. Copy `$LOCALAPPDATA/cargo-targets/tatic-staged-a/sweep/church-bv.exe`
    to `.../staged-exes/A.exe` and to `.../staged-exes/A2.exe`, and `$LOCALAPPDATA/cargo-targets/tatic-staged-b/sweep/church-bv.exe`
    to `.../staged-exes/B.exe` (explicit paths, no brace expansion).
  - Write `.../staged-exes/exes.txt` with arm A (`9df707a5`) and arm B (Task 3's commit) and `sha256sum` of the three exes.
  - Check that `git diff --stat 9df707a5 HEAD -- tools Cargo.toml Cargo.lock scripts` prints nothing. Then
    `mkdir -p "$LOCALAPPDATA/cargo-targets/tatic-staged-a-src/tools/runs/target/release"` and
    `cp tools/runs/target/release/runs.exe "$LOCALAPPDATA/cargo-targets/tatic-staged-a-src/tools/runs/target/release/"`.
- [ ] **Step 5: The gate**, from this worktree, which is B's tree with B's held files.
  - Launch, computing `X_D` in the same command:
    `X_D=$(cygpath -d "$LOCALAPPDATA/claude-runs/tatic/staged-exes"); powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name staged-gate-ab -Affinity CFF -MaxMemGB 20 -Detach -Command "bash docs/runs/2026-12-06/scripts/m1gates.sh $X_D 1 2 3"`.
  - The raw dir is on the launch line (`sed -n 's/^run [^ ]* started: .*, raw //p'`). Arm a Bash `run_in_background`
    `until` loop that exits when its `run.json`'s `"end"` is not `null`, with a 150-minute deadline.
  - Expected duration: 50 to 70 minutes (run `2026-12-07-rows1-gate-ab` took 49; B's build is slower per process, 2.5
    to 6.1 s against 1.0 to 2.9 s in the spike). Expected in `summary.txt` and `headline.txt`: aa
    `rules same in 9 of 9 loops; 0 of 6 arms failed`; ab `0 of 6 arms failed` (the rules differ in ab, by design).
  - If the aa is not "same in 9 of 9", or any arm failed: stop and report the headline and the first failing arm's
    `err` lines. The verdict is not computed.
- [ ] **Step 6: The cross half.** Launch from this worktree (the script runs `streams_ab.sh` from A's tree), computing the paths in the same command (`G` is the gate
  run's raw dir, found as the Global constraints say):
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name staged-cross -Affinity CFF -MaxMemGB 16 -Detach -Command "bash docs/runs/2026-12-08/scripts/staged_cross.sh <A tree, cygpath -d> <G, cygpath -d> <exes dir, cygpath -d>"`.
  - Arm the same watcher with a 90-minute deadline. Expected: 15 to 40 minutes, an estimate (six held-only cells,
    each three rule sets on four control bands plus `held_lt`, no sweep).
  - Expected headline: `cross: A streams_ab: 0 of 3 P cells failed; B streams_ab: 0 of 3 P cells failed`. If a cell
    failed: stop and report it.
- [ ] **Step 7: The verdict.** Read the numbers the logs already print, in a command of its own, and write them with
  the arithmetic to `verdict.txt` in the cross run's raw dir (files only; seconds):
  - Per arm and tree, `held` and `held_lt` as the Plan decisions say; the two conditions, and condition 1 with and
    without the `held_lt` terms; the ratios `G_B/G_A` and `X_B/X_A`. If `held_lt` differs between arms, say so as
    unexpected.
  - Build time per arm: `grep -rhoE 'built in [0-9]+ ms' <gate raw dir>/ab/s*_<arm> <gate raw dir>/ab/table_<arm>`
    (median and range); job CPU from the `total <arm>:` lines of `ab.log`; table-alone M as the Plan decision says.
    If no `CLASSES` line is found, say "unmeasured"; do not add a run for it.
  - Check B's class count: `grep -rhoE 'CLASSES [0-9]+ classes' <gate raw dir>/ab/s*_B | sort -u` shows `341866`
    (or the relearned count).
  - Report the run ids, A's and B's commits, every line of `verdict.txt`, and the aa and ab lines of `summary.txt`.

Model: sonnet (preconditions, stop conditions, reading a gate).

### Task 5: Findings, status and leftovers

**Files:**
- Modify: `docs/tier-cycle/12-the-rewriter-and-the-mined-rules.md` (a new last section), `PARKED.md`, the spec's and this
  plan's front matter, `docs/runs.md` (this plan's `staged-` rows)

**Interfaces:**
- Consumes: Task 4's report, and the run ids of Tasks 1-4.
- Produces: the record, on a pass or a fail.

- [ ] **Step 1: The findings section**, appended to doc 12 (1514 lines now; the index limit is 2000).
  - Title: `### The staged class table under rules mined for it: <one clause with the verdict and B's M against A's>
    (staged gate, 2026-12-08)` (the gate's actual date if it differs).
  - It states: (1) the rule in one sentence, linking the spec; (2) arms A and B by commit and the run ids
    (`staged-gate-ab`, `staged-cross`, `staged-key-check`, `staged-held-prove`, `staged-regen-held`); (3) the cross
    table, tree by arm, control and `held_lt`, the per-arm `held_lt` values stated (expected equal; a difference is
    unexpected), then the two conditions with their numbers, condition 1 with and without `held_lt`, and the verdict;
    (4) build time (median and range per arm), job CPU, table-alone M per arm; (5) the key check: refuted 0 of m, or
    the key learned again with its rounds; (6) the new fingerprint and count; (7) the sha256s from `exes.txt`;
    (8) "Held-out M recorded before commit `<B>` is on the first-found table; from `<B>` on (on main once merged), on
    the staged table."
  - Measurements only; link the spec for reasons. Run `bash scripts/check/doc_index_check.sh` and
    `bash scripts/check/cite_check.sh`.
- [ ] **Step 2: On a pass.**
  - Delete the `PARKED.md` entry "The class table's spelling depends on the order of enumeration (h3, l1)".
  - Add to "Cache the built class table": "Staged build (2026-12-08): median <a> ms against <b> ms first-found across
    the gate's processes (run `<id>`). The trigger is unchanged; making `lt` a pass over the arithmetic stage's lists
    is the first cut if it fires (spec, "Not verified")."
  - Set `status: done` on the spec and on this plan.
- [ ] **Step 3: On a fail.** Record the findings section with the cross table, do not merge, and set `status` per
  VERSIONING. Nothing else.
- [ ] **Step 4: Leftovers.** Add to `PARKED.md` (what, why parked, trigger, evidence by section name, status) only what
  the gate surfaced that the spec's "Not verified" does not already hold; none otherwise.
- [ ] **Step 5: Commit the record.**
  - `git add docs/runs.md` (this worktree started clean, so its only changes are this plan's rows); run
    `bash scripts/check/all.sh`.
  - `git add docs/tier-cycle/12-the-rewriter-and-the-mined-rules.md PARKED.md docs/superpowers/specs/2026-12-08-staged-class-table-design.md docs/superpowers/plans/2026-12-08-staged-class-table.md docs/runs.md`.
  - `git commit -m "staged t5: <pass|fail>: held-out M <A> against <B> summed over both trees; <condition 2 ratios>; build <ms>"`.
- [ ] **Step 6: The docs check.** Grep `PARKED.md`, `ROADMAP.md`, `docs/TOUR.md`, `CLAUDE.md`, `README.md` and
  `docs/learned-vs-fixed.md` for `OPS`, "first-found", "first found", "parse-first", "displac" and "decision 7" (the
  dated `docs/tier-cycle/` sections stay as written). Fix any stale wording or "held for" line, and list what was
  fixed or found stale.
- [ ] **Step 7: Clean up, once.**
  - `Get-Process` shows no leftovers of this plan (cargo, church-bv, runs, rustc, tail, python).
  - `git worktree remove "$LOCALAPPDATA/cargo-targets/tatic-staged-a-src"`, then delete
    `$LOCALAPPDATA/cargo-targets/tatic-staged`, `tatic-staged-a`, `tatic-staged-b` and
    `$LOCALAPPDATA/claude-runs/tatic/staged-exes` (the sha256s are in the findings section).

Model: sonnet (judgement on the outcome and the prose).
