---
status: done
---

# lt as a word, stage 1: arm B and the verdict Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make `lt` a word operator everywhere a term is valued, proved or mined (spec "Stage 1", items 1-4), run cell B and cell P beside a rerun of A, and read the pre-registered verdict.

**Architecture:** `LT`'s slot in `ops_for(n)` becomes the zero-extended comparison, and every rule law states the word sort; the machine still proves `lt` one bit at a time and `tree_proof` lifts its result to the word. The changes, file by file, are in "End-state fit".

**Tech Stack:** Rust (crate `church-bv`), bash (`scripts/study/`, `scripts/gate/`), `~/.claude/runs/run.ps1`.

**Spec:** `docs/superpowers/specs/2026-11-19-lt-word-spike-design.md` ("Stage 1", items 1-4, "The A/B", "What a no means"). Item 5 is out of scope (planned only on a yes); this plan moves one piece of it forward, the lift, into `tree_proof`, and drops item 3's one-bit case.

## Global Constraints

- Branch `lt-word` in `.worktrees/lt-word` only. The class table, its key and every `data/held_*.txt` stay as they are.
- `witnessed` (`rewrite/plan.rs`) keeps its `xor` default for `LT` (parked by Task 1): the miner reaches `Compiler::proof` without a kernel check (a `shr1`-rooted rule goes through `rewrite_law`, `rewrite/rules.rs#routed_rule`), so a panic there would kill a mine. A proof built through an argument holding an `lt` is therefore invalid until item 5's `good_lt_word`.
- The verdict path is count-only: cells score with `CHECK_FAST=1`, and the miner kernel-checks only `bitwise_law_k` and `every_input_law` (`prove_rule`, `rewrite/rules.rs`). The lift is not needed for the count; it keeps the lib's kernel-checked lt tests green under one sort. Neither change can bias B against P (both run `b.exe`) or A against P on lt-free laws (the changes touch only pairs holding an `lt`), so a non-zero A-P control is a real finding.
- `every_input_law` over n positions costs about n-fold the leaves of the old one-bit case for an `lt`-rooted rule routed there; nothing in the miner is time-bounded, so this changes run time, not acceptance.
- `scripts/gate/streams_ab.sh`, `scripts/gate/arm_env.sh` and `runs.exe` stay unchanged until Task 3's runs are done.
- Cargo: `-j 10`, `CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword` in the same command as every bare `cargo` below; full `--lib` runs through `run.ps1 -Kind probe -Affinity CFF -MaxMemGB 16`. `lib.rs` has `#![deny(dead_code, unused_imports)]`: before a code commit run the non-test `cargo check -j 10 -p church-bv` too.
- `rewrite/tests.rs` is at its size cap (1305 lines): new tests go in a new `rewrite/lt_word_tests.rs`.
- Commits: the CLAUDE.md guards that apply (`tour_check` for Task 1), the session's attribution line. In this worktree `cite_check.sh` reports 3 broken `scripts/experiments/` path cites (that directory exists only untracked in the main checkout); they predate this plan, so a run is clean when it shows no others.

## Review Focus

1. A mixed-root rule reaching `every_input_law`, proved over n positions.
2. A machine-proved `lt` law used under a word operator, compiled and kernel-checked.
3. The scorer's machine screen counting a whole-term fallback for an `lt` root against a word root, which the prover refuses.
4. A to P drift on the control bands, per loop and band.

Each has its test in Task 1 or Task 2.

## End-state fit

| Change | Target location | Replaces | Deletes |
|---|---|---|---|
| `lt_word`, `ops_for` slot 5 | `crates/church-bv/src/rewrite/term.rs` | `lt_u` as `LT`'s only meaning in terms | nothing (`lt_u` stays in `tatic-wasm`, used by `tree_proof`) |
| one sort | `rewrite/plan.rs`, `rewrite/laws.rs#law_proof` | the `lt`-root `bv_ty(1)` cases | `Compiler::ty`, `law_proof`'s one-bit branch |
| the lift | `machine.rs#tree_proof`, `rewrite/values.rs#k_var_law_to` | a one-bit statement for root-`lt` machine laws | `tree_proof`'s `last` branch, `k_var_law_to`'s `ty` parameter |
| every input over n positions | `rewrite/rules.rs#every_input_law` | `m` keyed on the left root | `m` |
| join steps across an `lt` root | `rewrite/join.rs#join_usable` | the `is_lt` guard | the guard and its doc clause |
| screen agrees with the prover on root kind | `rewrite/join.rs#machine_fallback` | a screen blind to `Machine::last` | nothing |
| one pool over `LT`, `Term::contains_op`, the straggler filter | `miner/candidates.rs`, `rewrite/term.rs` | `index_lt` | `index_lt`, `Pool::equal`'s branch |
| verdict reader | new `scripts/study/ltw_verdict.sh` and its `_check.sh` | nothing | nothing |

All of it is spike code, kept or dropped at the verdict (spec, "End-state fit"). On a yes, item 5 keeps the lift and adds `good_lt_word` and the closure sample.

---

### Task 1: lt as a word

**Files:**
- Modify: `crates/church-bv/src/rewrite/term.rs` (`ops_for`; new `pub fn lt_word`; new `Term::contains_op` beside `uses_add`)
- Modify: `crates/church-bv/src/rewrite/plan.rs` (delete `Compiler::ty`)
- Modify: `crates/church-bv/src/rewrite/laws.rs` (`law_proof`'s root; the stale "`lt` occurs only at the root" comment at `rewrite_plan`)
- Modify: `crates/church-bv/src/rewrite/rules.rs` (`every_input_law`)
- Modify: `crates/church-bv/src/machine.rs` (`tree_proof`'s `lt` branch; the `ops[5]` assertions of `lt_computes_and_its_laws_are_found_by_the_encoding_search`)
- Modify: `crates/church-bv/src/rewrite/values.rs` (`k_var_law_to`), `crates/church-bv/src/search.rs` (its caller)
- Modify: `crates/church-bv/src/rewrite/join.rs` (`join_usable`, `machine_fallback`'s screen, one test)
- Modify: `PARKED.md` (the `witnessed` entry; "Defined operators inside Term"), `docs/TOUR.md` (the `rewrite/` tests list)
- Create: `crates/church-bv/src/rewrite/lt_word_tests.rs`, declared `#[cfg(test)] mod lt_word_tests;` in `crates/church-bv/src/rewrite.rs`

**Interfaces:**
- Produces: `pub fn lt_word(n: usize) -> Expr` (`bv n -> bv n -> bv n`); `ops_for(n)[LT] == lt_word(n)`; `pub fn contains_op(&self, op: usize) -> bool` on `Term`; every `prove_rule` law states `Id(bv n, ..)`.

- [ ] **Step 1: Write the failing tests** in `rewrite/lt_word_tests.rs` (imports as `rewrite/tests.rs` has them):

```rust
#[test]
fn lt_word_is_the_zero_extended_comparison() {
    tatic_kernel::scoped(|| {
        for (a, b) in [(0u128, 0u128), (3, 5), (5, 3), (7, 7), (0, 15), (15, 0), (8, 9)] {
            let e = app2(ops_for(4)[LT], lit(4, a), lit(4, b));
            assert_eq!(normalize(&e), normalize(&lit(4, (a < b) as u128)), "lt {a} {b}");
        }
    });
}

#[test]
fn mixed_and_nested_lt_rules_prove_over_every_input() {
    let job = &mut Job::new(Setup::process());
    let rule = |l: &str, r: &str| (parse_term(l), parse_term(r));
    for (l, r) in [
        rule("and(lt(x, y), lt(y, x))", "0"),          // nested
        rule("and(lt(x, y), sub(0, -1))", "lt(x, y)"), // mixed, the left root a word
        rule("lt(x, y)", "and(lt(x, y), sub(0, -1))"), // mixed, the left root lt
    ] {
        assert!(prove_rule(job, 4, 2, &l, &r).is_some(), "{} = {}", l.show(), r.show());
    }
    let wrong = rule("and(lt(x, y), lt(x, z))", "lt(x, y)");
    assert!(prove_rule(job, 4, 3, &wrong.0, &wrong.1).is_none());
}

/// An `lt` operand stepped under `and`: whichever step proves it (the mined rule or the class table, both
/// machine laws through `tree_proof`), the plan's `Cong` needs that law at the word sort.
#[test]
fn a_machine_lt_law_is_used_under_a_word_operator() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let p = parse_term;
        let r = job.with_mined(vec![(p("lt(x, x)"), p("lt(-1, -1)"))], |job| rewrite_law(job, 4, 2, &p("and(lt(x, x), y)"), &p("and(lt(-1, -1), y)")));
        let (pf, s) = r.expect("proved");
        job.lemmas.ck("and(lt(x,x), y) = and(lt(-1,-1), y)", &pf, &s);
    })
}
```

And beside `fallback_counts_no_nested_lt_pair` in `rewrite/join.rs` (the `machine_fallback` test reads a private fn), `fallback_counts_no_mixed_root_pair`: the same body with `a = parse_term("lt(x, x)")` and `b = Term::ZERO` (equal as words, so `differs_in` is false; `moore_encoding` refuses roots that differ in `last`), asserting `[false, false]` and no fallback, then `assert!(join_usable(&a, &b))` (a rule between them is a join step).

- [ ] **Step 2: Run them to see them fail**

Run: `cargo test -j 10 -p church-bv --lib lt_word_tests fallback_counts_no_mixed`
Expected: `lt_word_is_the_zero_extended_comparison` fails (slot 5 yields `lit(1, ..)`); the mixed rules fail (their statements mix `bv 1` and `bv 4`); `a_machine_lt_law...` fails its `ck` or proves nothing; `fallback_counts_no_mixed_root_pair` reads `[false, true]`.

- [ ] **Step 3: Implement**
  - `term.rs`: `lt_word(n)` takes two words, compares them with `lt_u(n)` and zero-extends the bit (`bv 1 -> bv n`, bit 0 kept, bits 1..n false), in the `shift_bv` shape of `machine.rs`:
    ```rust
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(n),
        app2(app2(lt_u(n), var(3), var(2)), var(1), lam(bool0(), apps(var(1), std::iter::once(var(0)).chain((1..n).map(|_| f())).collect())))))))
    ```
    If the first test disagrees, fix the indices, not the test. `ops_for` puts it in slot 5 and its doc says `lt` is a 0/1 word. `contains_op(op)`: the op at the root or in either operand, recursively.
  - `plan.rs`: delete `Compiler::ty`; its three call sites write `bv_ty(self.n)` (or the `n` in scope).
  - `laws.rs`: `law_proof`'s `root` is `bv_ty(n)`; the comment above `lt_roots` says an `lt` root may also occur below other operators, and `lt_roots` stays (it is right for two `lt` roots).
  - `rules.rs`: `every_input_law` loses `m`: n positions under `ops_for(n)` always; its doc drops "or one for a root `lt`".
  - `machine.rs`: `tree_proof` loses its `last` branch: for an `lt` root it calls `k_var_law(n, k, t1, t2, ..)` like every other root, with a `per_bit` that pads `core`'s one output bit to the word, bits 1..n of both sides `f()` with proof `refl(f())` (the kernel's `refl`). This is the whole lift: the word whose bit 0 is the machine's output and whose other bits are false. `core` reads no operator table and is unchanged. The test's `ops[5]` assertions become `lit(n, ..)`.
  - `values.rs`: every `k_var_law_to` caller now passes `bv_ty(n)`, so it loses its `ty` parameter (`search.rs`, `machine.rs` and `rules.rs` callers updated) and its doc loses "or `Bv_1` for a root `lt`".
  - `join.rs`: `join_usable` drops `is_lt` and its doc clause. In `machine_fallback`, `screened` also requires the two sides' `Machine::parse(..).map(|m| m.last())` to be equal, each side parsed once, and the comment says why (the prover's `moore_encoding` refuses such a pair). The rewriter's stopper (`rewriter.rs`, `SUB | LT | SHL1 | SHR1`) and `abstract_atoms` already treat `LT` per node: no change (spec item 2's check, done in review).
  - `PARKED.md`: in "Operators as an `enum Op`, with their bit-level and kernel forms in the rows", the sentence (line-wrapped) "so an `lt` there would be witnessed as `xor`; not reached as far as checked, since `lt` terms occur only at roots (`miner.rs`, the pool's doc comment) and a law's arguments are subterms below its match" becomes "so an `lt` there is witnessed as `xor` (reached since lt-word stage 1: entry below)". Add that entry under "Proof shapes and compiled evaluation": **`witnessed` has no `lt` arm** — what: a built proof through an argument holding an `lt` is invalid, since `witnessed` falls to `xor`; reached since `lt` nests (the miner's unchecked `shr1` route through `rewrite_law` can build one; cells are count-only, so the verdict is unaffected); why parked: item 5's `good_lt_word` is planned only on a yes; trigger: a yes on the lt-word verdict, or any non-`CHECK_FAST` check of a nested-`lt` law; evidence: the spec's item 5; status: parked. In "Defined operators inside Term", drop `Compiler::ty` from the list of per-operator sites.
  - Docs sweep: `grep -rnE "only at the root|only at roots|one bit|one-bit|Bv_1|bv_ty\(1\)" PARKED.md ROADMAP.md docs/TOUR.md docs/tier-cycle crates/church-bv/src` and fix each claim this task makes stale (history and dated findings stay); `docs/TOUR.md`'s `rewrite/` line lists `rewrite/lt_word_tests.rs` beside `rewrite/tests.rs`. Run `bash scripts/check/tour_check.sh` and `bash scripts/check/cite_check.sh`.

- [ ] **Step 4: Run them to see them pass, then the lib**

Run: the Step 2 command, then `run.ps1 -Kind probe -Name ltw1-t1-lib -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword cargo test -j 10 -p church-bv --lib'"`, then `cargo check -j 10 -p church-bv`.
Expected: PASS, including `lt_root_rules_close_constant_false_laws`, `growing_rewrite_chains_are_cut`, `a_rule_past_every_route_is_proved_over_every_input` and `fallback_counts_no_nested_lt_pair`. Another failure that types an `lt` value as one bit is a site this plan missed: fix the site to the word sort and record it for the closing report.

- [ ] **Step 5: Commit**

```bash
git add crates/church-bv/src/rewrite/term.rs crates/church-bv/src/rewrite/plan.rs crates/church-bv/src/rewrite/laws.rs crates/church-bv/src/rewrite/rules.rs crates/church-bv/src/machine.rs crates/church-bv/src/rewrite/join.rs crates/church-bv/src/rewrite/values.rs crates/church-bv/src/search.rs crates/church-bv/src/rewrite.rs crates/church-bv/src/rewrite/lt_word_tests.rs PARKED.md docs/TOUR.md
git commit -m "feat(lt-word): lt is a word; root-lt machine laws lift to it"
```

(plus any file the docs sweep fixed).

### Task 2: the miner's pool over lt, and the verdict reader

Two independent parts, one review.

**Files:**
- Modify: `crates/church-bv/src/miner/candidates.rs` (`Pool`, `Pool::new`, `Pool::equal`, the straggler filter, docs; an inline `#[cfg(test)] mod tests`, since the test reads the private `index`)
- Create: `scripts/study/ltw_verdict.sh`, `scripts/study/ltw_verdict_check.sh`

**Interfaces:**
- Consumes: `Term::contains_op` (Task 1).
- Produces: `ltw_verdict.sh <gate run dir> <P run dir>`; the gate run dir holds `s<salt>_A` and `s<salt>_B`, the P run dir `s<salt>_P`, salts 1-3.

- [ ] **Step 1: Write the failing pool test** inline in `candidates.rs`:

```rust
#[test]
fn the_pool_over_lt_meets_words_without_duplicates() {
    let mut pool = Pool::new(4);
    let p = parse_term;
    assert!(pool.equal(&p("and(lt(x, y), sub(0, -1))")).contains(&p("lt(x, y)")), "a word meets an lt");
    assert!(pool.equal(&p("lt(x, x)")).contains(&Term::ZERO), "an lt meets a constant");
    assert!(pool.equal(&p("xor(lt(x, y), y)")).contains(&p("xor(y, lt(x, y))")), "an lt below a root");
    for g in pool.index.values() {
        let set: hashbrown::HashSet<&Term> = g.iter().collect();
        assert_eq!(set.len(), g.len(), "a class lists a term twice");
    }
}
```

Run: `cargo test -j 10 -p church-bv --lib the_pool_over_lt` → FAIL on the first assertion.

- [ ] **Step 2: Implement the pool**: the operator loop is `[0, 1, 2, 3, 4, LT]`; the `lt` roots over operands of sizes 1-3 go into `index` only when the operand sizes sum to at least 5 (the smaller ones are in `by_size`), and count in `terms`; delete `index_lt` and `Pool::equal`'s branch. The straggler filter in `candidates`: `t.contains_op(LT) || t.uses_add() && t.size() >= 3`; the cross-side route is unchanged. Docs: the `Pool` doc and the `terms` field (it now counts `lt` terms, so the printed pool size compares with stage 0's 10280 only as growth). Run the test, `the_pool_finds_terms_over_three_variables`, the full lib (`run.ps1 -Name ltw1-t2-lib`) and `cargo check` → PASS.

- [ ] **Step 3: Write the reader's check** `ltw_verdict_check.sh` (the `q2_verdict_check.sh` shape: fixtures under `mktemp -d`, a helper writing a cell's `failed`, `held.txt`, `held_lt_total.txt` and `held_bands.txt`, and helpers writing mine logs inline). The reader's output, one line each:

```
salt <s>: held_lt cut <c>; control P <p> cut <c>
stragglers <s>/<l>: A <n> B <n>
chosen <s>/<l>: <l> -> <r>
held_lt A <a> P <p> B <b> cut <c>; control cut <c>
verdict: YES | REAL BUT SMALL | NO | NO, UNANSWERED (<s>/<l> ...) | FINDING: A-P control <s>/<l> <band> | REFUSED: <why>
```

Its rules, from the spec ("The A/B", "What a no means"):
- Control M is a cell's `held.txt`, `held_lt` M its `held_lt_total.txt` (each over the 3 loops). A salt's cut is `(P - B) / P`, signed, 4 decimals; the pooled cut (last `held_lt` line, the pass rule, the floor) is `(ΣP - ΣB) / ΣP` over the 9 loops, for `held_lt` and control alike.
- REFUSED: a `failed` file non-zero, or any file missing.
- FINDING: some `held_bands.txt` row `<loop> <band> <laws> <free> <M>` with loop label 1-3 differs between A and P (A's `none` rows, appended from the table, are skipped); no verdict.
- pass: the `held_lt` cut is positive in all 3 salts, and the pooled `held_lt` cut exceeds the pooled control cut. YES: pass and the pooled `held_lt` cut ≥ 0.08. REAL BUT SMALL: pass, under 0.08. NO: not pass.
- UNANSWERED: a NO where every salt that fails (a `held_lt` cut not positive; or, when all three are positive, all three) has a loop where B has fewer than 20 lt stragglers. A failing salt whose loops are all supplied gives a plain NO. The short loops are listed. The floor is a weak guard: the count follows the law set, and stage 0's A had 50-59 per loop.
- A loop's lt straggler count: the distinct normalized pairs, over its two mine logs' `RULEMINER straggler <name>: <norm0> = <norm1> (...)` lines (`UNPROVED` ones included, as the spec counts), with an `lt` below a root (a side that, with one leading `lt(` stripped, still contains `lt(`); it reads `s<s>_<A|B>/cold_streams_streams_<l>_none/mine_{0,1}.log`. This form gives 50-59 per loop on stage 0's arm A:
  ```bash
  grep -h '^RULEMINER straggler' "$d"/mine_*.log | sed -E 's/^RULEMINER straggler [^:]*: //; s/ \([0-9]+ machine proofs.*$//' \
    | awk -F' = ' '{a=$1; b=$2; sub(/^lt\(/,"",a); sub(/^lt\(/,"",b); if (a ~ /lt\(/ || b ~ /lt\(/) print}' | sort -u | wc -l
  ```
- `chosen`: B's `RULEMINER chosen (...): <l> -> <r>` lines (both mine logs, distinct per loop) with an `lt` below a root on either side.

Cases, each asserting the `verdict:` line (and the line named). Unless a case says otherwise: per salt P `held_lt` 1000, control P 100 and B 99, A = P in every file, 25 lt stragglers per B loop.
- "yes": B `held_lt` 900, 900, 900 → `salt 1: held_lt cut 0.1000; ...`, pooled 0.1000, `YES`.
- "small": B 960, 960, 960 → pooled 0.0400 (above control 0.0100), `REAL BUT SMALL`.
- "no": B 900, 1010, 900 → `NO`.
- "unanswered": the "no" case with salt 2's loop 3 holding 19 distinct lt stragglers (its log also has two duplicate lines and one root-only `lt(x, y) = lt(0, y)`, which don't count, and one `UNPROVED` line, which does) → `NO, UNANSWERED (2/3)` and `stragglers 2/3: A 25 B 19`; "supplied failure": the same, plus salt 1 at B 1005 with all its loops supplied → plain `NO`.
- "control drift": A's `held_bands.txt` row for loop 2 band 3 has M one higher → `FINDING: A-P control 3/2 3`; "within-salt offset": in salt 1, loop 1 band 1 one higher and loop 2 band 1 one lower (equal `held.txt` totals) → `FINDING`.
- "a failed cell": `s2_P/failed` = 1 → `REFUSED`; a missing `s1_B/held_lt_total.txt` → `REFUSED`.
- "chosen": B logs with `RULEMINER chosen (+3 fixed, -40 size): and(lt(x, y), lt(y, x)) -> 0` and `... lt(x, x) -> lt(y, y)` → only the first as a `chosen` line.

Run: `bash scripts/study/ltw_verdict_check.sh` → FAIL (no reader).

- [ ] **Step 4: Write `ltw_verdict.sh`** (usage and a pointer to the spec's "The A/B" in its first four lines). Run the check → every case ok, exit 0.

- [ ] **Step 5: Commit** (two commits): `git add crates/church-bv/src/miner/candidates.rs` with `feat(lt-word): the miner's pool builds terms over lt in one index`; `git add scripts/study/ltw_verdict.sh scripts/study/ltw_verdict_check.sh` with `feat(lt-word): the stage-1 verdict reader`.

### Task 3: arms A and B, cell P, and the record

**Files:** the worktree's `docs/runs.md` (rows by `run.ps1`), new `docs/runs/2026-11-20/ltw-verdict.txt`, this plan's front matter.

- [ ] **Step 1: Build and freeze B**: `run.ps1 -Kind probe -Name ltw-build-b -Affinity CFF -MaxMemGB 16 -Command "bash -c 'CARGO_TARGET_DIR=C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword cargo build --profile sweep -j 10 -p church-bv'"`; copy `C:/Users/WINSTO~1/AppData/Local/cargo-targets/tatic-ltword/sweep/church-bv.exe` to `"$LOCALAPPDATA/claude-runs/tatic/ltw-exes/b.exe"`; record `git rev-parse HEAD`.

- [ ] **Step 2: Preflight**: no run row without an `end` and no orphan `church-bv.exe`; C: free over 5 GB (`(Get-PSDrive C).Free/1GB`); free RAM over 24 GB, else `JOBS=2`. `run.ps1` records CPU load and Defender itself.

- [ ] **Step 3: Run A and B**: `run.ps1 -Kind gate -Name ltw-gate-ab -Affinity CFF -MaxMemGB 24 -Detach -Command "bash -c 'JOBS=3 ARM_CACHE=C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/arm-cache bash scripts/gate/streams_ab.sh C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltw-exes/a.exe C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltw-exes/b.exe 1 2 3'"`, with a watcher on its `run.json`'s `end`.
Expected: exit 0; last line `streams_ab: rules same in <k> of 9 loops; 0 of 6 arms failed` (k reported). A reruns on purpose, since the cache key hashes `streams_ab.sh`, which changed at f03f73c and 443f893 after stage 0's run: its `held.txt` must be 1849/1721/1706, its `held_lt_total.txt` 2934 per salt, and each loop's `rules.txt` must `cmp` equal to `2026-11-20-ltw-arm-a`'s; a difference is a finding to root-cause and record before reading the verdict. Duration: stage 0's A gate took 5 min; B's larger pool (about 16-17k terms plus `lt` roots) and n-position every-input proofs make it longer, so expect 10-30 min. Record B's pool size (`RULEMINER pool of ...`); `run.json` has peak memory (stage 0's A arms peaked at 3.3-4.8 GB against the 8 GB per-arm cap). A panic, a failed B arm or a cap hit is a finding: root-cause it, fix it with a regression test, rebuild and refreeze `b.exe`, rerun.

- [ ] **Step 4: Run P**: `run.ps1 -Kind gate -Name ltw-cell-p -Affinity CFF -MaxMemGB 24 -Command "bash -c 'bash scripts/gate/streams_ab.sh --held-only C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/ltw-exes/b.exe C:/Users/WINSTO~1/AppData/Local/claude-runs/tatic/<gate run id> A 1 2 3'"`, the id from Step 3's `run.json`.
Expected: exit 0, three `salt <s> P: held <h>; held_lt <g>; failed 0` lines.

- [ ] **Step 5: Read and record**: `mkdir -p docs/runs/2026-11-20`, then `bash scripts/study/ltw_verdict.sh <gate run dir> <P run dir> > docs/runs/2026-11-20/ltw-verdict.txt`. The rows' notes give `b.exe`'s commit and profile, B's pool size, that A reran on purpose, the verdict line, and that the cells are count-only. The verdict reads with the spec's limits: a YES is count-only credit until item 5's sample passes (spec, "Count-only credit"); a NO holds for pairs and a size-5 pool, without the table (spec, "What a no means"). Front matter: this plan `done`; the spec's is left as it is. Commit `git add docs/runs.md docs/runs/2026-11-20/ltw-verdict.txt docs/superpowers/plans/2026-11-20-lt-word-stage-1.md` with `docs(runs): stage 1 of the lt-word spike, the verdict`. Then stop. The closing report offers, as the user's call: item 5 (on a yes), a triples run (on a NO, before closing the question), and on closing, the prose finding for main with the run ids, the leftovers in `PARKED.md` and the defined-operator table's trigger repointed at this verdict (spec, "End-state fit").
