---
status: draft
---

# Retire the model provers, then the kernel's scope API (callee stage 3) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: use superpowers:subagent-driven-development (recommended) or
> superpowers:executing-plans to implement this plan task by task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** the gate is the one prover: a term is installed only on `Verdict::Accepted`, every other term runs
interpreted, and the model provers behind `jit.rs#kernel_verify` (their model, encodings, tests, bench and docs) are
deleted, followed by the kernel's scope API that only they used.

**Architecture:** `JitEngine::prove_install` reads the gate's verdict and nothing else; `crates/tatic/src/proof.rs`
shrinks to the gate's module doc, and (decision g1) the gate becomes the top-level module `gate`. The kernel loses
`Scope`, `Binder`, `open`/`bind`/`close`/`abandon`, `check_open`/`infer_open` and (decision f1) `Node::Free`; one guard
keeps a second prover from coming back.

**Spec:** `docs/superpowers/plans/2026-12-02-cleanup.md` items RC1 and RC2, and the stage 3 section of
`docs/superpowers/specs/2026-12-03-callee-certificate-design.md` (with its "Stage 2 result"). They settle that all
three provers are deleted once the census condition holds; keeping `prove_closure_expr` for over-budget terms was
rejected (a second meaning of install).

Claims are marked CHECKED (read at d3a7bf2 or on `main`, or run) or INFERRED (not read or run; says what would confirm).

## Trigger: met, and the residue

The census condition holds (counts and splits: the spec's "Stage 2 result", cleanup RC1; run `2026-12-04-cc-s2-census-2`,
spike `docs/superpowers/spikes/2026-12-02-rc1-install-census.patch`), and the 100-table cap is decided on `main` (s1,
2026-12-05: `MAX_TABLES = 100` stays; PARKED "The 100-table cap"). The residue: 183 terms are over the gate's 2^21 work budget (182 once installed only by a prover, 180 from the
over-application fuzz), all `Accepted` at 2^23 (replay `2026-12-04-cc-s2-replay23-2`), and
now run interpreted; the budget stays (a latency policy needs a timed run, PARKED "A gate budget of 2^25"), and a
hotness-tiered re-gate goes to PARKED (Task 3). Branch `plan-stage3` sits at d3a7bf2, without `main`'s later commits (CHECKED: the
fuzz bound, `compile::Decline`, the pairing table count, containment tests): Task 1's first step brings them in.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| Gate-only install; verdict to cache entry | `crates/tatic/src/jit.rs#prove_install`, `try_install` | the `NotCovered => kernel_verify` arm; the single `NoUniversalProof` | `kernel_verify`, `calls_a_parameter`, module docs on the chain |
| Model provers gone | (nothing) | `proof.rs` model, `proof/{closures,universal,per_instance,denote}.rs` | those files, 4 test modules, `benches/proofs.rs` |
| Arity scan gone | (nothing) | `jit/shape.rs` `ArityUse`, `infer_closure_arities`, `scan_for_closure_calls` | the scan and its 4 tests |
| One top-level `gate` (g1) | `crates/tatic/src/gate.rs`, `gate/`, `gate/tests*` | the one-member `proof` namespace | `proof.rs` (its doc moves into `gate.rs`) |
| Type-system doc | `docs/proven.md` (curry typability, from `docs/types.md` §6.4) | `docs/types.md` | `docs/types.md` (decision i) |
| Scope API gone | (nothing) | `postulates.rs` scope fields and methods | `Scope`, `Binder`, `FreesMemo`, `abstract_frees*`, 7 methods; `tests/scopes.rs` (21 of its 27 tests deleted, 6 move) |
| `Free` gone (f1) | (nothing) | `Node::Free` in the kernel | the variant and its arms in about 15 files |
| Guard | `scripts/check/one_prover_check.sh` | `scripts/check/lemma_param_check.sh` | `lemma_param_check.sh` and its test |

RC2 follows RC1: `universal.rs` is the scope API's last user (42 hits, CHECKED), so one branch clears RC2's hold line.

## Global Constraints

- Tripwire: `crates/tatic/src/proof/tests/gate.rs` is at 930, so a new gate test goes in `proof/tests/gate_reach.rs`;
  `crates/tatic/tests/compile_fuzz.rs` is the one size-allowlist entry (1135 on `main`): a rewrite must not grow it, and
  its max is set from `wc -l` of the final file in the commit that shrinks it (line numbers below are d3a7bf2's or `main`'s: cite symbols, regrep at commit time) (the entry is deleted if the file falls to 1000 lines).
- Edit loop: the targeted test named in each step (name a module, never a bare `--lib`). Anything over about a minute
  (`-p tatic-wasm`, `compile_fuzz`, whole-module or whole-lib runs) goes through `~/.claude/runs/run.ps1 -Affinity CFF`
  from bash (12 GB cap); suites use `--no-fail-fast`. Full suite 7.5 min
  (run row `merge-gatecov-suite`); arm a watcher on each. Cargo with `-j 4` and at most 4 test threads; a separate
  `CARGO_TARGET_DIR` under `%LOCALAPPDATA%\cargo-targets\`.
- `bash scripts/check/all.sh` passes before every commit: `cite_check.sh` (via `path_cite_check.pl`) fails on a
  backticked path to a deleted file anywhere outside `docs/superpowers`, `docs/runs` and `docs/runs.md` (`docs/tier-cycle/`
  and `docs/related-work/` included, `.rs` comments too); `docs/TOUR.md` changes in the commit that moves a module or
  a glossary term (`tour_check.sh` also fails on a cited symbol that no longer exists).
- Tracked text files are CRLF: Edit tool, not `sed -i`; python only as a script file (`python -P f.py < /dev/null`). Never run `cargo fmt`. Never push, tag, merge or rebase, except the one merge of `main` that Task 1's first step asks the user to approve. Commit with explicit pathspecs after `git diff --stat`.
- A deletion lands after its last user is gone; every commit compiles and passes its targeted tests. Each deleting
  commit's body lists the files, line counts and tests it removed (the suite's pass is the check, not a count formula).

## Decisions for the user

**Decide (f: `Node::Free`)**

Once the scope API goes, nothing in production makes a `Free` (CHECKED: producers are `postulates.rs` scope methods;
`bin.rs` refuses to write one, so no stored format changes). Searched: church-bv needs none (`lemma_cache.rs:154` only
asserts `free() == 0`); f1 removes `spaces.rs`'s `free` column and `check.rs#free_escaped`. Novel: none survived (a variant is produced or deleted).
- f1 **Delete it, last kernel commit** (recommended): remove the variant and every arm (`expr.rs`, `spaces.rs`,
  `postulates.rs` (the `free()` checks), `check.rs`, `bin.rs`, `subst.rs`, `reduce.rs`, `show.rs`, `lib.rs` doc,
  `tatic-kernel/src/tests.rs` (the generator, lines 100-192), `src/tests/substitution.rs` (`with_free > 2_000`, 264), `src/tests/typing.rs` (13 hits),
  `tatic-kernel/tests/{kernel_fuzz,kernel_soundness_fuzz}.rs` (their `Node::Free` arms), `church-bv/src/lemma_cache.rs`).
    - Pro: a smaller trusted kernel, one less node kind per walk; Con: about 15 files; the generators lose a branch,
      which changes their seeds' streams.
- Rejected: keep it unproduced (a node kind with no producer).

**Decide (e: the guard)**

Searched: tried a guard on prover names (a renamed prover escapes it) and on the kernel's entry points in `crates/tatic`
production code (structural; survives renames); tried keeping `lemma_param_check.sh` (after Tasks 4 and 5 every name it
bans is gone; RC2 and the spec delete it). Removed: it and its test. Novel: e1 (no surveyed project lints for one prover).
- e1 **`one_prover_check.sh`, delete `lemma_param_check.sh`** (recommended): fails on any `tatic_kernel` path other
  than `CHECK_STACK` in a tracked `.rs` file under `crates/tatic/src/` outside `gate.rs`, `gate/`, `tests/`,
  `tests.rs`, `*_tests.rs` and `testing/` (path carve-outs only: a grep cannot see `#[cfg(test)]` items, and none is
  needed, CHECKED: the only other non-test use is `bin/repl.rs:97`'s `CHECK_STACK`); its `*_check_check.sh` plants a
  `tatic_kernel::check_in` use (a vacuous pass fails); no allowlist.
    - Pro: one rule; a renamed entry point still fails; Con: a `use tatic_kernel::{..}` is grepped on its line.
- Rejected: no guard (the deleted code is in git); it breaks the cleanup-leaves-a-guard rule.

**Decide (g: the `proof` module after the deletion)**

After Task 2 `proof.rs` is a module doc plus `pub mod gate;` (CHECKED: `gate.rs` and `gate/reach.rs` import nothing
from it; its other items are used only by the deleted files). Searched: tried keeping `proof` for a future second
prover (the guard forbids one). Removed: the `proof` level and the proof/gate vocabulary split. Novel: none survived (the choice is one name or two).
- g1 **Fold into `gate`, own commit at the end of Task 2** (recommended): `git mv` `proof/gate.rs`, `proof/gate/`,
  `proof/tests.rs`, `proof/tests/` to `gate.rs`, `gate/`, `gate/tests.rs`, `gate/tests/`; `proof.rs`'s doc becomes
  `gate.rs`'s; `lib.rs` `pub mod gate;`; every `proof::` path (76 sites by grep, `tatic-wasm/src/machine/source.rs`
  included), `gate_reach.rs`'s `include_str!("../gate/reach.rs")` (becomes `../reach.rs` from `gate/tests/`),
  `verify/typing/tests.rs:9`'s independence token `"proof"` (becomes `"gate"`), `compile_fuzz.rs`'s `use tatic::proof`
  (`tatic::gate`, 2 sites) and doc cites follow.
    - Pro: a level fewer, one name for the one prover; Con: churn in about 20 files, stale test filters in old run rows.
- g2 **Keep `proof` as the namespace.**
    - Pro: no churn; Con: a one-member namespace, two names for one thing.

**Decide (h: what `prove_install` does with the gate's refusals)**

Searched: tried reading both refusals as a no-op (`bool`, today's behaviour); nothing else removed. Novel: none survived (a refusal is returned or dropped; h1 and h2 are the ends).
- h1 **`Result<(), CacheEntry>`** (recommended): `Rejected` is `FailedVerification`, `NotCovered` is `NoUniversalProof`.
    - Pro: a gate refutation shows in `Stats`; Con: `CacheEntry` becomes `pub(crate)`, two new tests, and an honest
      `Rejected` now fails the `a_branch` fuzz's `verification_failures == 0` (none occur today).
- h2 **Keep `bool`** (installed iff `Accepted`): no new tests, `CacheEntry` stays private.
    - Pro: a smaller change; Con: a compiler bug the gate catches reads like a budget decline.

**Decide (i: `docs/types.md`)**

Searched: nothing removed; novel: none survived (a doc is kept or folded). The doc is the provers' type system; its one live part is §6.4 (curry typability).
- i1 **Delete it, fold §6.4 into `proven.md`** (recommended).
    - Pro: no doc for a gone design; Con: 484 lines leave the tree.
- i2 **Keep it, mark the provers' sections history.**
    - Pro: no loss; Con: a second doc to keep true about a deleted design.

## Tasks

Paths in Tasks 3 to 5 (the guard included) are written for g1 (`gate.rs`); under g2 read `proof/gate*`. Task 1 is
written for h1; under h2 skip the two `gate_reach` tests and the `.map_err(Some)?` plumbing, keep `CacheEntry` private
and `prove_install` a `bool` (installed iff `Accepted`).

### Task 1: Install on the gate's `Accepted` alone; the tests read the gate

**Files:** `crates/tatic/src/jit.rs`, `jit/tests.rs`, `proof/tests/gate_reach.rs`, `proof/tests/gate.rs`, `proof/gate.rs`
(comments), `lang/syntax/tests.rs` (all under `src/`); `crates/tatic/tests/compile_fuzz.rs`; `scripts/check/size_allowlist.txt`;
this plan (`status: active`, decisions f, e, g, h, i picked).

Interfaces (decision h1; `CacheEntry` (an enum) and `Stats` live in `jit.rs`; `CacheEntry` is private today and
becomes `pub(crate)`, since `gate_reach.rs` and `gate.rs` tests name it). `Rejected` caches `FailedVerification`
(a compiler bug, counted), `NotCovered` caches `NoUniversalProof` (CHECKED: census and the `a_branch` fuzz have 0 honest `Rejected`):
- `pub(crate) fn prove_install(terms: &TermStore, h: Hash, frag: &compile::CompiledFragment, _typed: WellTyped) -> Result<(), CacheEntry>`:
  `Err(FailedVerification)` on `Rejected`, `Err(NoUniversalProof)` on `NotCovered`. `try_install` (`jit.rs:264`) maps
  it with `.map_err(Some)?` into its existing `Err(Some(entry))`.
- `CacheEntry` keeps all variants and `Stats` all fields, none renamed (`verification_failures` and
  `declined_no_universal_proof` are read by `jit/tests.rs`, `compile_fuzz.rs` and `docs/proven.md`; regrep by symbol);
  their doc comments lose the "universal theorem" wording.
- The called-parameter terms `kernel_verify` refused by `calls_a_parameter` never reach the gate: `well_typed` (F3)
  declines them first as `IllTyped`. PARKED m6 is unchanged; F3 becomes the only guard for that class, and its
  existing test (`verify/typing/tests.rs`, `self_application_open_terms_and_closure_parameters_are_declined`, CHECKED) covers it.
- Callers of `prove_install` (CHECKED by grep): `jit.rs:264`; `jit/tests.rs:131` and `719` (`.is_ok()`), `729`
  (`.is_err()`); `proof/tests/gate.rs:532` and `673` (both assert a `Rejected` verdict, so `.is_err()`: nothing moves).
  One test of the deleted modules moves to `jit/tests.rs` unchanged (census `Accepted`):
  `a_curried_closure_over_applied_through_an_if_agrees_with_the_interpreter` (`proof/tests/closures.rs:699`).
  `universal.rs:72`'s `a_closure_typed_loop_carried_parameter_compiles_and_is_kernel_verified` does not move:
  `jit/tests.rs:437` has a test of that name and shape.

Steps:
- [ ] First, ask the user to approve `git merge --ff-only main` on `plan-stage3` (d3a7bf2 is an ancestor of `main`, CHECKED,
  so it is a fast-forward; only this untracked plan differs); then regrep every line number below, which are d3a7bf2's.
- [ ] Before editing, run `demo` and the REPL on the three `div`/`mod` lines of cleanup RC1's first spike (wrapper,
  `-Kind probe -Name cc-s3-before`; REPL input in `2026-12-02-rc1-census-tests/census/repl-out.txt`'s run folder, an older commit: a cross-check, not the baseline); save the `is_kernel_verified` lines (`bin/demo.rs:70-121`, `bin/repl.rs:169`).
- [ ] (h1) Test first, in `gate_reach.rs`: `a_rejected_term_counts_as_a_verification_failure` (the If-swap mutant of
  `straight_line` through `prove_install` gives `Err(FailedVerification)`) and `a_term_over_the_budget_is_cached_as_no_universal_proof`
  (`doubling(s, 13)` through `compiled`, the builders of `a_term_over_the_budget_is_not_covered` at `gate.rs:565`, inside that file's `big(..)` stack helper: no new generator; gives `Err(NoUniversalProof)`); both fail to compile until it changes.
- [ ] Change `prove_install` and its five callers; delete `kernel_verify` (326-339), `calls_a_parameter` (430-438), the
  chain's module docs (33-57, 22) and `prove_install`'s doc sentence; reword `proof/gate.rs:9,53`, `compile_fuzz.rs:288`.
- [ ] `jit/tests.rs` (these call the private `kernel_verify`, so they change in this commit):
    - delete `a_parameter_that_is_only_called_gets_no_universal_proof` (54-67; its commit-body note says F3's test above covers it).
    - `a_closure_argument_of_the_wrong_arity_gets_no_proof` (84-99): drop the `kernel_verify` and
      `prove_closure_expr_instance` asserts, keep the specialisation assert, rename it to what it asserts.
    - `the_installation_proof_is_about_the_specialised_term` (118-136): drop `!kernel_verify(h)`.
    - 474, 535: drop the `prove_tail_recursive_universal` asserts; `the_gates_verdict_is_final_for_covered_terms`
      (711-731): drop line 727 (the mutant is not installed); add the moved test named above.
- [ ] `compile_fuzz.rs`:
    - `compiled_and_interpreted_agree_on_random_terms` (366-437 on `main`): count closure-typed-recursive seeds with
      `jit.is_kernel_verified(h)` and assert the count > 0 (it weakens "every seed gets a universal proof": census seed
      `b2fb11d7` is over budget); drop `it` from `gen_closure_typed_recursive`'s tuple (`gen_program`'s `Option<Hash>` becomes a `bool`). Keep
      `use tatic::proof` (37): the `a_branch` test still calls `proof::gate::gate` (820-821); g1 renames it.
    - `over_application_block_terms_..` (851-915): `jit.stats.compiled` counts installs, and about 180 of the 300
      seeds are now over budget (compiled, not installed), so main's `compiled == 0` guard (895-899) would fail on
      them. Call `compile::compile_specialised_why(&s, term)` for every seed instead: `Err(TableCap)` is capped, any
      other `Err` fails; `capped_count == CAPPED` and the agreement assert stay. Keep the install floor
      `kernel_verified_count > 0` (about 116 seeds still install, INFERRED from the census); rename the test ("kernel-checked").
    - `a_branch_..` docs (726, ~775-790): replace the `prove_closure_expr` and "refusal of theorems about a called
      parameter" text with F3. Lower `size_allowlist.txt`'s max to the new length.
- [ ] `lang/syntax/tests.rs:289-315`: the message names the gate, not `prove_closure_expr_instance`. Run (wrapper, about 5 min): `cargo test -j 4 -p tatic --lib -- proof::tests::gate jit::tests
  --test-threads 4` and `cargo test -j 4 -p tatic --test compile_fuzz -- --test-threads 4`. Expected: pass. Then rerun `demo` and the REPL (probe, `-Name
  cc-s3-after`) and diff the saved lines: a `yes` that became `no` must be a term over the 2^21 budget (the gate's
  `NotCovered` reason); any other reason stops the plan (a class the census missed). TOUR lines 86 and 210 (prose on
  `kernel_verify`, `NotCovered`); `tour_check.sh`; `all.sh`. Commit: `jit: install on the gate's Accepted alone;
  Rejected counts as a verification failure; tests read the gate`.

### Task 2: Delete the model provers

**Files:** delete `crates/tatic/src/proof/{closures,universal,per_instance,denote}.rs`,
`crates/tatic/src/proof/tests/{basics,closures,per_instance,universal}.rs`, `crates/tatic/benches/proofs.rs`; edit
`crates/tatic/src/proof.rs`, `proof/tests.rs`, `proof/tests/gate.rs` (the `left_sum` helper used by `per_instance.rs:484`
stays; line 403's `crate::proof::eval::apply_term` becomes `crate::lang::eval::apply_term`), `crates/tatic/src/jit/shape.rs`,
`crates/tatic/Cargo.toml` (`[[bench]]` `proofs`), `scripts/gate/bench_ab.sh:8`, `crates/tatic-kernel/src/postulates.rs:241`,
`crates/tatic-kernel/tests/kernel_soundness_fuzz.rs:11`, `crates/tatic/src/bin/demo.rs:37,79`, `docs/TOUR.md`, the path cites below.

- [ ] `proof.rs` keeps a short module doc ("the gate is the one prover") plus `pub mod gate;` and the test module;
  `proof/tests.rs` drops `check_instance_proof` and the four `mod` lines. The survivors `baseline`, `held_out`,
  `modules`, `toy_table` take `use super::*` (and `held_out`/`modules` use `shape::`, `Shape`): each gets its own `use`s
  for what `proof.rs` and `tests.rs` gave it, and only imports nothing uses are dropped.
- [ ] `jit/shape.rs`: delete `ArityUse`, `infer_closure_arities`, `scan_for_closure_calls` (234-320) and `scan_of`
  with the four `the_scan_*` tests (358-406); then drop the `hashbrown` import (line 8, used only by the scan) and
  `Shape::VarCall`'s `root` field (read only by the deleted `closures.rs:212`; the other matches use `..`). Reword every surviving comment that names a deleted thing: the grep below
  is the work list (CHECKED examples: `jit/compile/tests.rs:249,271,453,522`, `jit/tests.rs:484,487`, `support/samples.rs:93`).
- [ ] Before deleting the four test modules, check that every compile or apply assert in them (`grep -nE
  "try_compile|compile_specialised|check_closed_closure_proof|pipeline_term|jit.apply"`; `closures.rs` alone has 21 helper
  calls) has a twin in `jit/tests.rs` or `jit/compile/tests.rs` for the same shape (`jit/tests.rs:437` twins the
  closure-typed loop-carried parameter term); a shape with none moves as a test, with its commit-body note.
- [ ] Path cites: the work list is what `path_cite_check.pl` and `tour_check.sh` report (CHECKED examples: TOUR 35-36, 61,
  106-108, 146 `EquivalenceProof`, a deleted symbol; `docs/proven.md:182`; tier-cycle `44`, `02`, `14-the-kernel/07`). A
  cite in history gets "(deleted in the commit `proof: delete the model provers`)" beside the path (a commit cannot
  name its own hash); the `postulates.rs:241` comment names no deleted file. `docs/types.md` cites go in Task 3.
- [ ] Run `cargo build -j 4 -p tatic --all-targets` and grep its output for `warning: unused` / `never used`: expected
  none. Then (wrapper) `cargo test -j 4 -p tatic --lib --
  --test-threads 4` and `cargo test -j 4 -p tatic --test compile_fuzz -- --test-threads 4`; and
  `git grep -nE "kernel_verify|prove_closure|prove_tail_recursive_universal|denote_closure|ArithPostulates|EquivalenceProof|eval_dyn_|combinator_return_type|ArityUse|infer_closure_arities|scan_for_closure_calls|debug_assert_has_type|check_closed_closure_proof" -- crates` (and `docs/**/*.md`, script comments, by the same list): expected no hit outside `crates/tatic-kernel/src/check.rs` (its `eval_dyn` comments are history prose; reword if they cite a deleted path). `proof\.rs` is not in this grep: the file survives until g1.
- [ ] `tour_check.sh`, `all.sh`. Commit: `proof: delete the model provers; the gate is the one prover`.
- [ ] (g1) Own commit `gate: fold the proof module into gate` (mechanical, no behaviour change): the `git mv`s of
  decision g1, `proof.rs` deleted (its doc merges into `gate.rs`'s own `//!`; `gate.rs` gains `#[cfg(test)] mod tests;`),
  every path follows, `docs/TOUR.md`, `PARKED.md` and the docs that cite them
  (`git grep -nE "proof/gate|proof::gate|proof::tests|proof/tests|tatic::proof|proof\.rs"` outside `docs/superpowers`,
  `docs/runs`, `docs/runs.md`; tier-cycle cites are included, since `path_cite_check.pl` skips only those, and exempts
  only a line saying deleted/removed/restore/revert etc., not "moved": write "(removed in the commit `gate: fold the
  proof module into gate`; now `crates/tatic/src/gate.rs`)" beside a history cite, or fix the path). Surviving `proof.rs` comments (`tatic-kernel/src/subst.rs:7`,
  `check.rs:599`, `tests/rules.rs:283`, `jit/shape.rs`, `jit/compile.rs:27`, `demo.rs:79`, `support/samples.rs`) are reworded here. Run `cargo build -j 4 --workspace --all-targets`,
  `cargo test -j 4 -p tatic --lib gate -- --test-threads 4`, `cite_check.sh`, `tour_check.sh`, `all.sh`.

### Task 3: Docs follow

**Files:** `docs/proven.md`, `docs/types.md` (delete), `docs/design-notes.md`, `docs/benchmarks.md`, `docs/syntax.md:97`,
`README.md`, `PARKED.md`, `jit.rs` (`docs/types.md` §6.4 cites at 234, 239), `docs/TOUR.md`
and every other file citing `docs/types.md` (the Grep bullet below finds them).

- [ ] `proven.md` "What's actually proven" (62-328): one prover; rewrite or delete each section naming a deleted prover or
  test (`kernel_verify`, `prove_closure_expr*`, `prove_tail_recursive_universal`, `denote_closure`,
  `debug_assert_has_type`, `proof::tests::fibonacci_*`, "for the chain": lines 73-139, 173, 205-232, 304-322, 362-365 at
  d3a7bf2, CHECKED by grep; list the sections in the commit body); (i1) move §6.4 there (curry typability) and delete
  `types.md`; the code and TOUR cites point at `docs/proven.md`, the history docs get "(deleted in the commit
  `docs: one prover; ...`)" beside the path; drop the `--bench proofs` lines (33, 51).
- [ ] `benchmarks.md`: the `--bench proofs` lines and section. The spec and cleanup RC1/RC2 are edited once, in Task 5's last commit.
- [ ] PARKED: delete "A universal proof for a call through a closure-typed variable" (its prover is gone); keep "A shared
  children walk for `Shape` (AR8)", its evidence reworded: `scan_for_closure_calls` and the provers' walkers are gone, the
  walkers of `compile.rs`, `gate.rs` and `gate/reach.rs` remain (CHECKED: `Shape` matches there), so the deferred work is live; rewrite
  "A source-only gate budget", "The gate's time on an operator swap" (271; its trigger names `kernel_verify`'s path),
  "One piece memo", "A gate budget of 2^25" (add "all 183 stage-3 residue terms fit 2^23 (run
  `2026-12-04-cc-s2-replay23-2`)"; its trigger becomes "a timed verdict on 2^23 at stage-2 cost"; 431 names
  `kernel_verify`), stage-2 m4; strike one clause in each of "The type system, taken as a whole" (four of its five
  notions are gone: `ArityUse`, the provers' `Denoted`, the kernel `Clo_k` encoding, `calls_a_parameter`; only `typing.rs` remains, so reword the count and recheck its trigger), "A step budget for the JIT's
  evaluation" (the `eval_concrete_dyn` sentence) and "Closure specialisation's V1 and C" (`prove_tail_recursive_universal`
  as the size comparison); add "A hotness-tiered re-gate for over-budget terms" (what: a budget-`NotCovered` term retried
  after N interpreted calls at a larger budget, off the caller's thread; why parked: a new cache state and a thread, own
  plan; trigger: a timed verdict on 2^23, or hot over-budget terms; evidence: run `2026-12-04-cc-s2-replay23-2`).
- [ ] `git grep -nE "kernel_verify|prove_closure|prove_tail_recursive_universal|proof\.rs|universal\.rs|per_instance|denote_closure|denote\.rs|types\.md|--bench proofs|debug_assert_has_type|proof::tests::fibonacci|for the chain" -- .
  ':!docs/superpowers' ':!docs/runs' ':!docs/runs.md'`: only "(deleted in ...)" cites or history prose may remain.
- [ ] `all.sh`. Commit: `docs: one prover; types.md folded into proven.md; PARKED and spec follow stage 3`.

### Task 4: Delete the kernel's scope API (RC2)

**Files:** `crates/tatic-kernel/src/postulates.rs`, `src/tests/scopes.rs` (delete), `src/tests.rs` (line 270),
`src/tests/theorems.rs`, `src/tests/memo.rs`, `src/hc.rs:5` (its comment names `abstract_frees_in`).

- [ ] Move to `tests/theorems.rs` the push tests `push_rejects_an_entry_that_isnt_a_type`,
  `push_rejects_a_postulate_with_a_loose_var`, `push_rejects_a_forward_const` (`push_rejects_a_postulate_with_a_free` is deleted with `scopes.rs`: its variant goes in Task 5); and to `tests/memo.rs` the
  region tests `scoped_escapes_only_when_outermost`, `a_handle_from_a_closed_region_is_dead`,
  `a_dead_handle_prints_as_dead` (they test `expr.rs`'s `scoped` and handles, which live on).
- [ ] Delete from `postulates.rs`: fields `params`, `next_free`, `scopes`; `Scope`, `FreesMemo`, `abstract_frees`,
  `abstract_frees_in`, `Binder`; `open`, `bind`, `close`, `abandon`, `open_ctx`, `check_open`, `infer_open`; the header
  comments' scope paragraphs (rewrite the module doc at line 1, which keeps the combinators). `push`'s and `prove`'s closedness checks stay.
- [ ] `tests/theorems.rs`: `an_open_statement_or_proof_is_refused` (44) is built from `open`/`bind`/`abandon` and is the
  only test that `prove` refuses a non-closed statement or proof (`postulates.rs:141`): rewrite it as
  `a_loose_statement_or_proof_is_refused` with no scope (`prove(id(ty, var(0), var(0)), refl(a))` and
  `prove(id(ty, a, a), var(0))` are both `is_err()`, `globals.len()` stays 3; no `Free`, so Task 5 keeps it). Delete
  `scopes.rs` (its other 21 tests test only the deleted API) and its `mod` line.
- [ ] Run `cargo build -j 4 --workspace --all-targets`, then (wrapper) `cargo test -j 4 -p tatic-kernel -p church-bv -- --test-threads 4`. Expected: pass. Before the commit,
  grep `crates/tatic-kernel` and `crates/church-bv` for `\bScope\b`, `Binder::`, `abstract_frees`, `check_open`,
  `infer_open` (no stale import or comment remains; `ir_fuzz.rs`'s own `Scope` and `CtxBinder` are unrelated). TOUR
  (kernel section), `docs/decisions/2026-11-30-a-more-novel-kernel.md:329` (a dated note, not a rewrite), `all.sh` (the
  old `lemma_param_check` still passes). Commit: `kernel: delete the scope API (its last user, universal.rs, is gone)`.

### Task 5: Delete `Node::Free` (f1), swap the guard (e1), end measurements

**Files:** kernel files listed under f1; `crates/church-bv/src/lemma_cache.rs`; `PARKED.md` ("Unordered binders and
commutative canonical forms": strike the `Free`/scopes/`check_open` clause and the "a `Free` parameter's type depends"
sentence; recheck its trigger); `docs/TOUR.md` (drop the **Free** term: line 153 cites `check.rs#free_escaped`); new
`scripts/check/one_prover_check.sh` and `one_prover_check_check.sh`; delete `scripts/check/lemma_param_check.sh` and
`lemma_param_check_check.sh`; `CLAUDE.md` (its `lemma_param_check` line becomes the `one_prover_check` line).

- [ ] Delete `Node::Free` and its arms (including `postulates.rs`'s `free()` closedness checks in `push` and `prove`);
  kernel tests `tests/substitution.rs` and `tests/typing.rs` build `Node::Free` terms (cut or rewrite them; `git grep -n
  "Node::Free" -- crates` is empty before the commit); `lemma_cache.rs:154`'s assert drops `free()`; drop the TOUR **Free**
  term. Run `cargo build -j 4 --workspace --all-targets`, then (wrapper) `cargo test -j 4 -p tatic-kernel -p church-bv -p tatic-wasm -- --test-threads 4` (the fuzzers
  included), `tour_check.sh`. Expected: pass. Commit: `kernel: delete Node::Free (no producer since the scope API)`.
- [ ] The guard and its test, on the `lib.sh` `repo`/`want`/`finish` pattern of `lemma_param_check_check.sh`: the test fails
  on a planted `tatic_kernel::check_in` use in `crates/tatic/src/jit.rs`, passes on `CHECK_STACK`, test code, `gate.rs`, `gate/` and a clean tree; run the guard on the real tree; `all.sh` and `all.sh --tests`.
- [ ] End measurements: full suite through the wrapper, `run.ps1 -Kind gate -Name cc-s3-suite -Affinity CFF -Command
  "cargo test -j 4 --workspace --no-fail-fast -- --test-threads 4"`, expected pass. Write "Stage 3 result" into the spec
  with the run ids; mark cleanup RC1 and RC2 done (RC2's hold line included) and the spec's stage 3 done; set this plan, the spec and `2026-12-03-callee-classes.md` to `status: done`
  after leftovers are in `PARKED.md`. Commit: `check: one_prover_check replaces lemma_param_check; stage 3 result`.

## Not verified

- The census covers the default test set only: ignored tests, the benches (6 terms), the demo's 9 and three REPL
  lines (INFERRED from RC1's first spike) are not in it; Task 1 diffs demo and REPL. `main`'s effect on the
  `compile_fuzz` counts is read, not run; the 116 installing seeds is INFERRED.
