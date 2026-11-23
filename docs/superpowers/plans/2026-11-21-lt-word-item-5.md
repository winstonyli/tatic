---
status: done
---

# lt as a word, item 5: buildability and the closure sample Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make a proof built through an argument that holds an `lt` valid (the `good_lt_word` witness), then test whether the laws B frees and P doesn't really build and check (spec "Stage 1", item 5).

**Architecture:** `witnessed` (`rewrite/plan.rs`) builds each argument's `GoodBv` witness operator by operator and sends `lt` to its `xor` default today. `good_lt`'s borrow chain, padded to n bits, is the witness for `lt_word`.

**Spec:** `docs/superpowers/specs/2026-11-19-lt-word-spike-design.md` ("Stage 1" item 5, whose sample rules are binding verbatim; "End-state fit").

## Global Constraints

- B's rules for salt s: `<gate>/s<s>_B/cold_streams_streams_3_none/rules.txt`. P is B's exe on A's rules (run `2026-11-20-ltw-cell-p`, `streams_ab.sh --held-only`), and cell P kept no loop folders, so P's rules are `<gate>/s<s>_A/cold_streams_streams_3_none/rules.txt`. `<gate>` is run `2026-11-20-ltw-gate-ab`.
- A check is the gate's held check: the lines of `held_env <rules> <laws>` (`scripts/gate/arm_env.sh`, Windows paths) as the environment of `<exe> rule-set-kernel-check < /dev/null`. The full check drops the `CHECK_FAST=1` line from that list.
- Read a check by its `CHECKED <p> laws kernel-checked (<f> with no whole-term machine proof), ...` line (parse as `streams_ab.sh`'s `held` does). Free means p = 1 and f = 1. "Builds and checks" means exit 0 and free in the full check; a bad proof panics in `Lemmas::ck` (exit 101, no `CHECKED` line). A full check that reads proved 0 or free 0 counts as not built.
- A fast check with no `CHECKED` line, under B or P, refuses the sample (exit 2), as `held` refuses: a crashed P check would otherwise read "not free under P".

## Review Focus

- `lt` inside `lt` (`lt(lt(x, y), z)`) as a rule argument: the witness recursion types at n bits at every level (Task 1's test).
- The witness `witnessed` returns must have the type `GoodBv (ops_for(n)[LT] a b)` exactly, so that conversion holds where `Plan::Law` applies it.
- A one-law process may count differently from the gate's 1000-law batch, which shares memos and join state in one `Job`. The record compares each salt's B-free rate over the visited laws with the gate's loop-3 rate (176, 237 and 216 of 1000, `held_lt_bands.txt`).

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| `good_lt_into(n, vec, m)`: `good_lt`'s body with the result padded to m bits | `tatic-wasm/src/encoding/good.rs` | `good_lt`'s body (`good_lt(n)` becomes `good_lt_into(n, lt_u(n), 1)`) | nothing |
| `witnessed`'s `LT` arm (lemma `good_lt_word{n}` = `good_lt_into(n, lt_word(n), n)`) | `rewrite/plan.rs#witnessed` | the `xor` default for `LT` | the silent outer default: `1 \| 2 \| 3` named, `_` unreachable |
| `ltw_sample.sh`, `ltw_sample_check.sh` | `scripts/study/` | nothing | nothing |
| PARKED: `witnessed has no lt arm` | branch `PARKED.md` | | deleted, with the lines quoting it |

The arm, not a witness table beside `ops_for`, as the spec decided; the table belongs to the parked "Operators as an `enum Op`" entry. All of it is spike code on branch `lt-word`. On main: one finding paragraph and `PARKED.md` statuses, set by the sample's result.

---

### Task 1: the `lt` witness

**Files:**
- Modify: `crates/tatic-wasm/src/encoding/good.rs` (`good_lt` → `good_lt_into`)
- Modify: `crates/church-bv/src/rewrite/plan.rs#witnessed`
- Test: `crates/church-bv/src/rewrite/lt_word_tests.rs`
- Modify: `PARKED.md` (branch)

**Interfaces:**
- Produces: `pub fn good_lt_into(n: usize, vec: Expr, m: usize) -> (Expr, Expr)`: `good_vec(n, vec, ..)` over `good_lt`'s borrow chain, bits `[c, f() x (m - 1)]`, witnesses `[gc, good_bit(false) x (m - 1)]`; `good_lt(n)` stays as `good_lt_into(n, lt_u(n), 1)` (its one caller, `lowering_and_lt_witnesses_check`, is unchanged).

- [ ] **Step 1: Write the tests** in `lt_word_tests.rs`:

```rust
/// A rule instantiated at an argument with an `lt` inside an `lt`: `Plan::Law` takes the argument's witness from
/// `witnessed`, which must be `GoodBv (lt_word ..)` at every level.
#[test]
fn a_rule_at_a_nested_lt_argument_builds_and_checks() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (p, a) = (parse_term, "lt(lt(x, y), z)");
        let (l, r) = (p(&format!("and({a}, {a})")), p(a));
        let (pf, s) = job.with_mined(vec![(p("and(x, x)"), p("x"))], |job| rewrite_law(job, 4, 3, &l, &r)).expect("proved");
        job.lemmas.ck("and(a, a) = a at a nested lt", &pf, &s);
    })
}

/// The `lt` witness at the miner's width, alone.
#[test]
fn good_lt_word_checks() {
    tatic_kernel::scoped(|| {
        let (p, ty) = good_lt_into(4, lt_word(4), 4);
        tatic_wasm::encoding::ck("good_lt_word n=4", &p, &ty);
    })
}

/// A three-variable rule with an `lt` below its root proves at n = 4 (spec item 5; passes since stage 1, a regression test).
#[test]
fn a_three_variable_nested_lt_rule_proves() {
    let job = &mut Job::new(Setup::process());
    let (l, r) = (parse_term("and(lt(x, y), z)"), parse_term("and(lt(x, y), and(z, sub(0, -1)))"));
    assert!(prove_rule(job, 4, 3, &l, &r).is_some());
}
```

(The spec's mixed-root test is `mixed_and_nested_lt_rules_prove_over_every_input`, already there.)

- [ ] **Step 2: Run them; the first must fail in `ck`**

Run: `cargo test --profile sweep -p church-bv --lib lt_word_tests -- --test-threads 1`, through `run.ps1 -Kind probe -Affinity CFF`.
Expected: `good_lt_word_checks` does not compile until `good_lt_into` exists (comment it out for this run); `a_rule_at_a_nested_lt_argument_builds_and_checks` fails in `ck` (a witness of `xor`); the three-variable test passes. If the first test passes, it reaches no `Plan::Law` with an `lt` argument: find the path it took (class table, join or machine) and pick a law that does, before Step 3.

- [ ] **Step 3: Implement** `good_lt_into` (the body moves from `good_lt`), and in `witnessed` the arm `LT => (lt_word(n), shared_lemma(job, format!("good_lt_word{n}"), |_| good_lt_into(n, lt_word(n), n)).0)`, the bitwise arm named `1 | 2 | 3`, and `_ => unreachable!("no witness for operator {o}")`.

- [ ] **Step 4: Run** `cargo test --profile sweep -p church-bv --lib` and `cargo test --profile sweep -p tatic-wasm --lib lowering_and_lt`, through the wrapper. Expected: all pass, the church-bv count up by 3.

- [ ] **Step 5: PARKED and commit.** Delete the branch entry "`witnessed` has no `lt` arm", and in the "Operators as an `enum Op`" entry replace the sentence quoting it ("so an `lt` there is witnessed as `xor` ...") and the lists of `witnessed`'s arms with the arms as they now stand (`good_lt_word` beside `good_add` to `good_shr1`). Run `size_check.sh`, `test_placement_check.sh` and `cite_check.sh`, then commit the five files with explicit paths: `feat(rewrite): the lt witness, witnessed's lt arm (lt-word item 5)`.

### Task 2: the closure sample script

**Files:**
- Create: `scripts/study/ltw_sample.sh`, `scripts/study/ltw_sample_check.sh`

**Interfaces:**
- Produces: `ltw_sample.sh <exe> <gate run dir> <out dir>` (law file `LTW_HELD`, default `crates/church-bv/data/held_lt.txt`). Per salt: `salt <s>: visited <v> found <f> also_freed_by_P <a> built <b>`. Then `sample: found <F> built <B> also_freed_by_P <A>` and a last line `sample: PASS` or `sample: FAIL (<reason>)`. Exit 0 on PASS, 1 on FAIL, 2 on a usage error, a missing file, a fast check with no `CHECKED` line, or a law count L with gcd(7, L) != 1. Per law: `<out dir>/s<s>/<index>/` with its law file and logs. Writes `$RUN_DIR/headline.txt` (the last line) when `RUN_DIR` is set.

- [ ] **Step 1: Write the check** (`ltw_sample_check.sh`, the shape of `ltw_verdict_check.sh`): a fixture gate dir (rules files whose text names their arm), a fixture law file through `LTW_HELD`, and a stub exe (bash) that answers from `CHECK_LAWFILE`, `CHECK_RULES` and whether `CHECK_FAST` is set. Cases:

| case | fixture | asserted |
|---|---|---|
| pass | 10 B-free, P-not-free laws per salt, all build | `sample: PASS` |
| skip | a machine-proved law (f = 0) and a law P frees too | neither found; `also_freed_by_P 1` |
| stride | a header line and 20 laws (21 lines, a multiple of 7) | no refusal; salt 1 visits 0, 7, 14, 1, 8, ... (folder order) |
| shortfall | salt 2 has 9 qualifying laws, salts 1 and 3 have 10 | `found 9`; `FAIL (found 29 < 30)` |
| boundary | 3 of 30 full checks exit 101, then 4 | PASS, then `FAIL (built 26 of 30 < 90%)` |
| refusal | a missing rules file; P's fast check prints no `CHECKED` | exit 2 both |

- [ ] **Step 2: Run it.** Expected: every case fails (no script).

- [ ] **Step 3: Implement.** The laws are the file's lines holding ` = ` (as `read_laws` reads them; `held_lt.txt` has a header line, so L is 1000, not its 1001 lines = 7 x 11 x 13). Visit order per salt: index `7k mod L`, k = 0..L-1. B's fast check on each; on free, P's fast check; found if P is not free, else `also_freed_by_P`; stop at 10 found. Then the full check of each found law under B. Pass iff F >= 30 and `B * 10 >= F * 9` (integers). Header comment naming spec item 5 and the check.

- [ ] **Step 4: Run the check.** Expected: `ltw_sample_check: ok`.

- [ ] **Step 5: Commit** after `layout_check.sh` and `cite_check.sh`: `feat(study): the lt-word closure sample (item 5)`.

### Task 3: the run and the record

- [ ] **Step 1: Build** `cargo build --profile sweep -j 10 -p church-bv` (target `tatic-ltword`, through the wrapper, as `2026-11-20-ltw-build-b`) and copy `sweep/church-bv.exe` to `%LOCALAPPDATA%\claude-runs\tatic\ltw-exes\b5.exe`. Fast counts can't differ from the gate's `b.exe`: `CHECK_FAST` skips `law_proof`, and the crate changed only there since `fecbb0e`.

- [ ] **Step 2: Run the sample** from the worktree root (about 3 x 55 B checks, 3 x 12 P checks and 30 full checks, a second or more each; the full checks build their lemmas with no cache):

```bash
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name ltw-item5-sample -Affinity CFF -Command "bash scripts/study/ltw_sample.sh C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltw-exes/b5.exe C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/2026-11-20-ltw-gate-ab \"%RUN_DIR%\sample\""
```

Expected: headline `sample: PASS` or `sample: FAIL (...)`. Either is the result; a FAIL is not rerun.

- [ ] **Step 3: Record.**
    - Branch: the run row; this plan `status: done`.
    - Main, `docs/tier-cycle/12-the-rewriter-and-the-mined-rules.md`, lt-word section: the per-salt counts, the B-free rate over visited laws beside the gate's, the run id, pass or fail.
    - Main `PARKED.md`:
        - "Defined operators inside `Term`" (a): on a pass, trigger met (the table becomes a Decide for the user, unstarted); on a fail, it stays parked and the yes stays count-only credit (spec, "Stage 1").
        - "The class table's `lt` sort ...": status from "held for the lt-word item 5 sample" to the outcome.
        - The "Operators as an `enum Op`" entry's line on `witnessed`'s `xor` default: the branch now has the `lt` arm.
    - Commit each side with explicit paths after `cite_check.sh` and `tour_check.sh`.
