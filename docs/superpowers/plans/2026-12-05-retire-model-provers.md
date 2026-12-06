---
status: active
---

# Retire the model provers, then the kernel's scope API (callee stage 3) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: use superpowers:subagent-driven-development (recommended) or
> superpowers:executing-plans to implement this plan task by task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** the gate is the one prover: a term is installed only on `Verdict::Accepted`, every other term runs
interpreted, and the model provers behind `jit.rs#kernel_verify` (their model, encodings, tests, bench and docs) are
deleted, followed by the kernel's scope API that only they used.

**Architecture:** `JitEngine::prove_install` reads the gate's verdict and nothing else; `crates/tatic/src/proof.rs`
shrinks to the gate's module doc, and the gate becomes the top-level module `gate`. The kernel loses
`Scope`, `Binder`, `open`/`bind`/`close`/`abandon`, `check_open`/`infer_open` and `Node::Free`; one guard
keeps a second prover from coming back.

**Spec:** `docs/superpowers/plans/2026-12-02-cleanup.md` items RC1 and RC2, and stage 3 of "Stages and pass conditions" in
`docs/superpowers/specs/2026-12-03-callee-certificate-design.md` (with its "Stage 2 result"). They settle that all
three provers are deleted once the census condition holds; keeping `prove_closure_expr` for over-budget terms was
rejected (a second meaning of install).

Claims are marked CHECKED (read in this worktree, 2026-12-05, or run) or INFERRED (not read or run; says what would confirm).

## Trigger: met, and the residue

The census condition holds (counts and splits: the spec's "Stage 2 result", cleanup RC1; run `2026-12-04-cc-s2-census-2`,
spike `docs/superpowers/spikes/2026-12-02-rc1-install-census.patch`), and the 100-table cap is decided (s1,
2026-12-05: `MAX_TABLES = 100` stays; PARKED "The 100-table cap"). The residue: 183 terms are over the gate's 2^21 work budget (182 once installed only by a prover, 180 from the
over-application fuzz), all `Accepted` at 2^23 (replay `2026-12-04-cc-s2-replay23-2`), and
now run interpreted; the budget stays (a latency policy needs a timed run, PARKED "A gate budget of 2^25"), and a
hotness-tiered re-gate goes to PARKED (Task 3).

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| Gate-only install; verdict to cache entry | `crates/tatic/src/jit.rs#prove_install`, `try_install` | the `NotCovered => kernel_verify` arm; the single `NoUniversalProof` | `kernel_verify`, `calls_a_parameter`, module docs on the chain |
| Model provers gone | (nothing) | `proof.rs` model, `proof/{closures,universal,per_instance,denote}.rs` | those files, 4 test modules, `benches/proofs.rs` |
| Arity scan gone | (nothing) | `jit/shape.rs` `ArityUse`, `infer_closure_arities`, `scan_for_closure_calls` | the scan and its 4 tests |
| One top-level `gate` | `crates/tatic/src/gate.rs`, `gate/`, `gate/tests*` | the one-member `proof` namespace | `proof.rs` (its doc moves into `gate.rs`) |
| Type-system doc | `docs/proven.md` (curry typability, from `docs/types.md` §6.4) | `docs/types.md` | `docs/types.md` |
| Scope API gone | (nothing) | `postulates.rs` scope fields and methods | `Scope`, `Binder`, `FreesMemo`, `abstract_frees*`, 7 methods; `src/tests/scopes.rs` (21 of its 27 tests deleted, 6 move) |
| `Free` gone | (nothing) | `Node::Free` in the kernel | the variant and its arms in about 15 files |
| Guard | `scripts/check/one_prover_check.sh` | `scripts/check/lemma_param_check.sh` | `lemma_param_check.sh` and its test (its church-bv rule holds by the API's absence after Tasks 4 and 5) |

RC2 follows RC1: `universal.rs` (42 hits) and `denote.rs` are the scope API's last users (CHECKED), so one branch clears RC2's hold line.

## Global Constraints

- Tripwire: `crates/tatic/src/proof/tests/gate.rs` is at 930, so a new gate test goes in `proof/tests/gate_reach.rs`;
  `crates/tatic/tests/compile_fuzz.rs` is the one size-allowlist entry (1135): a rewrite must not grow it, and
  its max is set from `wc -l` of the final file in the commit that shrinks it (the entry is deleted if the file falls to 1000 lines). Cites below are symbols; the few line numbers are 2026-12-05's, so regrep at commit time.
- Edit loop: the targeted test named in each step (name a module, never a bare `--lib`). Anything over about a minute
  (`-p tatic-wasm`, `compile_fuzz`, whole-module or whole-lib runs) goes through `~/.claude/runs/run.ps1 -Affinity CFF`
  from bash (12 GB cap); suites use `--no-fail-fast`. Full suite 7.5 min
  (run row `merge-gatecov-suite`); arm a watcher on each. Cargo with `-j 4` and at most 4 test threads; a separate
  `CARGO_TARGET_DIR` under `%LOCALAPPDATA%\cargo-targets\`.
- `bash scripts/check/all.sh` passes before every commit: `cite_check.sh` (via `path_cite_check.pl`) fails on a
  backticked path to a deleted file anywhere outside `docs/superpowers`, `docs/runs` and `docs/runs.md` (`docs/tier-cycle/`
  and `docs/related-work/` included, `.rs` comments too); `docs/TOUR.md` changes in the commit that moves a module or
  a glossary term (`tour_check.sh` also fails on a cited symbol that no longer exists).
- Tracked text files are CRLF: Edit tool, not `sed -i`; python only as a script file (`python -P f.py < /dev/null`). Never run `cargo fmt`. Never push, tag, merge or rebase. Commit with explicit pathspecs after `git diff --stat`.
- A deletion lands after its last user is gone; every commit compiles and passes its targeted tests. Each deleting
  commit's body lists the files, line counts and tests it removed (the suite's pass is the check, not a count formula).

## Decisions (2026-12-05)

Decided by the user; none is open, and no new architectural choice came up in the re-check.
- f1 **Delete `Node::Free`**, the last kernel commit: once the scope API goes nothing in production makes one (CHECKED:
  the producers are `postulates.rs`'s scope methods; `bin.rs` refuses to write one, so no stored format changes; church-bv
  only asserts `free() == 0`). It also removes `spaces.rs`'s `free` column and `check.rs#free_escaped`; the generators lose
  a branch, so their seeds' streams change (Task 5 re-reads each count threshold, e.g. `with_free > 2_000`, and the soundness fuzz loses its `Free`-replacement mutant kind, stated in the commit). Rejected: keep it unproduced.
- e1 **`one_prover_check.sh` replaces `lemma_param_check.sh`**: fails on any `tatic_kernel` path other than `CHECK_STACK`
  in a tracked `.rs` file under `crates/tatic/src/` outside `gate.rs`, `gate/`, `tests/`, `tests.rs`, `*_tests.rs` and
  `testing/` (path carve-outs only; CHECKED: the one other non-test use is `bin/repl.rs`'s `CHECK_STACK`); a `use tatic_kernel::{..}` is grepped on its line; no allowlist. Rejected: no guard, and a guard
  on prover names (a rename escapes it).
- g1 **Fold `proof` into a top-level `gate` module**, its own commit at the end of Task 2 (CHECKED: `gate.rs` and
  `gate/reach.rs` import nothing from `proof.rs`). Rejected: keep `proof` as a one-member namespace.
- h1 **`prove_install` returns `Result<(), CacheEntry>`**: `Rejected` is `FailedVerification`, `NotCovered` is
  `NoUniversalProof`; `CacheEntry` becomes `pub(crate)`. Rejected: `bool` (a compiler bug the gate catches would read
  like a budget decline).
- i1 **Delete `docs/types.md`, fold its §6.4 (curry typability) into `docs/proven.md`**. Rejected: keep it with the
  provers' sections marked history.

## Tasks

### Task 1: Install on the gate's `Accepted` alone; the tests read the gate

**Files:** `crates/tatic/src/jit.rs`, `jit/tests.rs`, `proof/tests/gate_reach.rs`, `proof/tests/gate.rs`, `proof/gate.rs`
(comments), `lang/syntax/tests.rs` (all under `src/`); `crates/tatic/tests/compile_fuzz.rs`; `scripts/check/size_allowlist.txt`;
this plan (`status: active`).

Interfaces (h1; `CacheEntry` (an enum) and `Stats` live in `jit.rs`; `CacheEntry` is private today and
becomes `pub(crate)`, since `gate_reach.rs` and `gate.rs` tests name it). `Rejected` caches `FailedVerification`
(a compiler bug, counted), `NotCovered` caches `NoUniversalProof` (CHECKED: census and the `a_branch` fuzz have 0 honest `Rejected`):
- `pub(crate) fn prove_install(terms: &TermStore, h: Hash, frag: &compile::CompiledFragment, _typed: WellTyped) -> Result<(), CacheEntry>`:
  `Err(FailedVerification)` on `Rejected`, `Err(NoUniversalProof)` on `NotCovered`. `try_install` maps
  it with `.map_err(Some)?` into its existing `Err(Some(entry))`.
- `CacheEntry` keeps all variants and `Stats` all fields, none renamed (`verification_failures` and
  `declined_no_universal_proof` are read by `jit/tests.rs`, `compile_fuzz.rs` and `docs/proven.md`; regrep by symbol);
  their doc comments lose the "universal theorem" wording.
- The called-parameter terms `kernel_verify` refused by `calls_a_parameter` never reach the gate: `well_typed` (F3)
  declines them first as `IllTyped`. PARKED m6 is unchanged; F3 becomes the only guard for that class, and its
  existing test (`verify/typing/tests.rs`, `self_application_open_terms_and_closure_parameters_are_declined`, CHECKED) covers it.
- Callers of `prove_install` (CHECKED by grep): `jit.rs#try_install`; `jit/tests.rs` (`the_installation_proof_is_about_the_specialised_term`
  and `the_gates_verdict_is_final_for_covered_terms`: `.is_ok()` once, `.is_err()` once); `proof/tests/gate.rs` (`covered_code_with_an_unreadable_line_or_ill_formed_is_rejected_and_not_installed`
  and `extra_calls_in_covered_code_are_rejected_not_uncovered`: both assert a `Rejected` verdict, so `.is_err()`: nothing moves).
  One test of the deleted modules moves to `jit/tests.rs` unchanged (census `Accepted`):
  `a_curried_closure_over_applied_through_an_if_agrees_with_the_interpreter` (`proof/tests/closures.rs`).
  `proof/tests/universal.rs`'s `a_closure_typed_loop_carried_parameter_compiles_and_is_kernel_verified` does not move:
  `jit/tests.rs` has a test of that name and shape.

Steps:
- [ ] Before editing, run `demo` and the REPL on the three `div`/`mod` lines of cleanup RC1's first spike (wrapper,
  `-Kind probe -Name cc-s3-before`; REPL input in `2026-12-02-rc1-census-tests/census/repl-out.txt`'s run folder, an older commit: a cross-check, not the baseline); save the `is_kernel_verified` lines (`bin/demo.rs` and `bin/repl.rs`'s "kernel-checked equivalence proof" prints).
- [ ] Test first, in `gate_reach.rs`: `a_rejected_term_counts_as_a_verification_failure` (the If-swap mutant of
  `straight_line` through `prove_install` gives `Err(FailedVerification)`) and `a_term_over_the_budget_maps_to_no_universal_proof` (assert with `matches!`: `CacheEntry` holds wasmtime values and derives no `PartialEq`)
  (`doubling(s, 13)` through `compiled`, inside `big(..)` (both `pub(super)` in `proof/tests/gate.rs`, as in its `a_term_over_the_budget_is_not_covered`): no new generator; gives `Err(NoUniversalProof)`); both fail to compile until it changes.
- [ ] Change `prove_install` and its callers; delete `kernel_verify`, `calls_a_parameter`, the "Installation takes both
  halves" module-doc paragraph, the "theorem that types a parameter as a closure" sentence and `prove_install`'s doc
  sentence; reword `is_kernel_verified`'s doc, `proof/gate.rs`'s two `kernel_verify` comments (module doc, `Verdict` doc) and `compile_fuzz.rs`'s `gen_closure_typed_recursive` doc.
- [ ] `jit/tests.rs` (these call the private `kernel_verify`, so they change in this commit):
    - delete `a_parameter_that_is_only_called_gets_no_universal_proof` (its commit-body note says F3's test above covers it).
    - `a_closure_argument_of_the_wrong_arity_gets_no_proof`: drop the `kernel_verify` and
      `prove_closure_expr_instance` asserts, keep the specialisation assert, rename it to what it asserts.
    - `the_installation_proof_is_about_the_specialised_term`: drop `!kernel_verify(h)`.
    - `a_closure_typed_loop_carried_parameter_compiles_and_is_kernel_verified` and
      `a_closure_created_in_a_self_call_argument_capturing_a_closure_typed_loop_parameter_compiles_and_gets_a_universal_proof`:
      drop the `prove_tail_recursive_universal` asserts. `the_gates_verdict_is_final_for_covered_terms`:
      drop the `kernel_verify` assert (the mutant is not installed); add the moved test named above.
- [ ] `compile_fuzz.rs`:
    - `compiled_and_interpreted_agree_on_random_terms`: count closure-typed-recursive seeds with
      `jit.is_kernel_verified(h)` and assert the count > 0 (it weakens "every seed gets a universal proof": census seed
      `b2fb11d7` is over budget); drop `it` from `gen_closure_typed_recursive`'s tuple (`gen_program`'s `Option<Hash>` becomes a `bool`). Keep
      `use tatic::proof`: the `a_branch` test still calls `proof::gate::gate` and `proof::gate::Verdict` (its mutant-table
      check); g1 renames them. Its `compiled_count` is `stats.compiled > 0`, i.e. installs: the `> SEEDS / 10` floor is INFERRED to hold.
    - `over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs`: `jit.stats.compiled` counts installs
      (`try_install` bumps it after the cache insert), and about 180 of the 300
      seeds are now over budget (compiled, not installed), so the `stats.compiled == 0` guard would fail on
      them. Call `compile::compile_specialised_why(&s, term)` for every seed instead: `Err(Decline::TableCap)` is capped, any
      other `Err` fails; `capped_count == CAPPED` and the agreement assert stay. Keep the install floor
      `kernel_verified_count > 0` (about 116 seeds still install, INFERRED from the census). Keep the test's name:
      PARKED "The 100-table cap" and `docs/runs/2026-12-02/scripts/rc1_total.py` cite it.
    - `a_branch_that_goes_wrong_off_the_samples_is_never_installed` and `gen_wrong_off_sample` docs: replace the `prove_closure_expr` and "refusal of theorems about a called
      parameter" text with F3. Lower `size_allowlist.txt`'s max to the new length.
- [ ] `lang/syntax/tests.rs` (the `inc`/`twice` test): the message names the gate, not `prove_closure_expr_instance`. Run (wrapper; duration unmeasured, the full suite is 7.5 min): `cargo test -j 4 -p tatic --lib --bins -- --test-threads 4` (the whole
  lib: a test elsewhere may assert an install of a now over-budget term; `bin/repl.rs` has one) and `cargo test -j 4 -p tatic --test compile_fuzz -- --test-threads 4`. Expected: pass. Then rerun `demo` and the REPL (probe, `-Name
  cc-s3-after`) and diff the saved lines: a `yes` that became `no` must be a term over the 2^21 budget (the gate's
  `NotCovered` reason); any other reason stops the plan (a class the census missed). TOUR's flow step 9 and `Verdict (gate)` entry (prose on
  `kernel_verify`, `NotCovered`); `tour_check.sh`; `all.sh`. Commit: `jit: install on the gate's Accepted alone;
  Rejected counts as a verification failure; tests read the gate`.

### Task 2: Delete the model provers

**Files:** delete `crates/tatic/src/proof/{closures,universal,per_instance,denote}.rs`,
`crates/tatic/src/proof/tests/{basics,closures,per_instance,universal}.rs`, `crates/tatic/benches/proofs.rs`; edit
`crates/tatic/src/proof.rs`, `proof/tests.rs`, `proof/tests/gate.rs` (the `left_sum` helper used by `per_instance.rs`
stays; its one `crate::proof::eval::apply_term` becomes `crate::lang::eval::apply_term`), `crates/tatic/src/jit/shape.rs`,
`crates/tatic/Cargo.toml` (`[[bench]]` `proofs`), `scripts/gate/bench_ab.sh` (the `--bench proofs` usage line),
`crates/tatic-kernel/src/postulates.rs` (the `cong_n` comment naming `proof/universal.rs`),
`crates/tatic-kernel/tests/kernel_soundness_fuzz.rs` (its `ArithPostulates` comment), `crates/tatic/src/bin/demo.rs` (its `denote_closure` and `proof.rs` comments), `docs/TOUR.md`, the path cites below.

- [ ] `proof.rs` keeps a short module doc ("the gate is the one prover") plus `pub mod gate;` and the test module;
  `proof/tests.rs` drops `check_instance_proof` and the four `mod` lines. The survivors `baseline`, `held_out`,
  `modules`, `toy_table` take `use super::*` (and `held_out`/`modules` use `shape::`, `Shape`): each gets its own `use`s
  for what `proof.rs` and `tests.rs` gave it, and only imports nothing uses are dropped.
- [ ] `jit/shape.rs`: delete `ArityUse`, `infer_closure_arities`, `scan_for_closure_calls` (with their doc blocks) and `scan_of`
  with the four `the_scan_*` tests; then drop the `hashbrown` import (used only by the scan, CHECKED) and
  `Shape::VarCall`'s `root` field (read only by the deleted `closures.rs`; the other matches use `..`, CHECKED). Reword every surviving comment that names a deleted thing: the grep below
  is the work list (CHECKED examples: `jit/compile/tests.rs`, `jit/tests.rs`, `lang/syntax/tests.rs`, `support/samples.rs`).
- [ ] Before deleting the four test modules, check that every compile or apply assert in them (`grep -nE
  "try_compile|compile_specialised|check_closed_closure_proof|pipeline_term|jit.apply"`; `closures.rs` alone has 21 helper
  calls) has a twin in `jit/tests.rs` or `jit/compile/tests.rs` for the same shape (`jit/tests.rs` twins the
  closure-typed loop-carried parameter term); a shape with none moves as a test, with its commit-body note.
- [ ] Path cites: the work list is what `path_cite_check.pl` and `tour_check.sh` report (CHECKED examples: TOUR's `proof.rs`
  and `proof/{closures,...}.rs` bullets, flow (b)'s `kernel_verify` steps, the `EquivalenceProof` entry, a deleted symbol;
  `docs/proven.md`; tier-cycle `44`, `02`, `14-the-kernel/07`). The script exempts a line, or the one after it, that contains
  deleted, removed, git show, recover, restore, revert, untracked or gitignored (any case), so a cite in history gets
  "(deleted in the commit `proof: delete the model provers`)" beside the path (a commit cannot
  name its own hash); the `postulates.rs` comment names no deleted file. `docs/types.md` cites go in Task 3.
- [ ] Run `cargo build -j 4 -p tatic --all-targets` and grep its output for `warning: unused` / `never used`: expected
  none. Then (wrapper) `cargo test -j 4 -p tatic --lib --
  --test-threads 4` and `cargo test -j 4 -p tatic --test compile_fuzz -- --test-threads 4`; and
  `git grep -nE "kernel_verify|prove_closure|prove_tail_recursive_universal|denote_closure|ArithPostulates|EquivalenceProof|eval_dyn_|combinator_return_type|ArityUse|infer_closure_arities|scan_for_closure_calls|debug_assert_has_type|check_closed_closure_proof" -- crates scripts` (comments included): expected no hit outside `crates/tatic-kernel/src/check.rs` (its `eval_dyn` comments are history prose; reword if they cite a deleted path). Docs are Task 3's grep. `proof\.rs` is not in this grep: the file survives until g1.
- [ ] `tour_check.sh`, `all.sh`. Commit: `proof: delete the model provers; the gate is the one prover`.
- [ ] Own commit `gate: fold the proof module into gate` (mechanical, no behaviour change): `git mv` `proof/gate.rs`, `proof/gate/`,
  `proof/tests.rs`, `proof/tests/` to `gate.rs`, `gate/`, `gate/tests.rs`, `gate/tests/`; `proof.rs` deleted (its doc merges into `gate.rs`'s own `//!`; `gate.rs` gains `#[cfg(test)] mod tests;`);
  `lib.rs` `pub mod gate;`; every `proof::` path (about 70 sites by `git grep -n "proof::" -- crates`, in `jit.rs`, `jit/{compile,tests}.rs`,
  `testing/closure_trace.rs` and `gate/tests/closure_containment.rs` (their `crate::proof::gate::reach::{Reach, closures}`, `pub(crate)`),
  `tatic-wasm/src/{print.rs,machine/source.rs}` comments and the survivors); `gate/tests/gate_reach.rs`'s `include_str!("../gate/reach.rs")` (becomes `../reach.rs`);
  `verify/typing/tests.rs`'s independence token `"proof"` (becomes `"gate"`); `compile_fuzz.rs`'s `use tatic::proof` and its two `proof::gate::` uses (`tatic::gate`); the survivors' `use super::*` now read `gate.rs`
  (each test file keeps its own `use`s). Docs follow: `docs/TOUR.md`, `PARKED.md` and the docs that cite them
  (`git grep -nE "proof/gate|proof::gate|proof::tests|proof/tests|tatic::proof|proof\.rs"` outside `docs/superpowers`,
  `docs/runs`, `docs/runs.md`; tier-cycle cites are included, since `path_cite_check.pl` skips only those, and its exemption
  (above) does not read "moved": write "(removed in the commit `gate: fold the
  proof module into gate`; now `crates/tatic/src/gate.rs`)" beside a history cite, or fix the path). Surviving `proof.rs` comments (the `git grep -n "proof\.rs" -- crates` hits: `tatic-kernel`'s
  `subst.rs`, `check.rs`, `tests/rules.rs`, `jit.rs`, `jit/{shape,compile,tests}.rs`, `demo.rs`, `compile_fuzz.rs`, `support/samples.rs`) are reworded here. Run `cargo build -j 4 --workspace --all-targets`,
  `cargo test -j 4 -p tatic --lib gate -- --test-threads 4`, `cite_check.sh`, `tour_check.sh`, `all.sh`.

### Task 3: Docs follow

**Files:** `docs/proven.md`, `docs/types.md` (delete), `docs/design-notes.md`, `docs/benchmarks.md`, `docs/syntax.md` (its `denote_closure` sentence),
`README.md` (its `proof.rs` diagram line and path list), `PARKED.md`, `jit.rs` (its two `docs/types.md` §6.4 cites in `try_install`), `docs/TOUR.md`
and every other file citing `docs/types.md` (the Grep bullet below finds them).

- [ ] `proven.md` "What's actually proven" (the section between "Validation" and "Fuzzing"): one prover; rewrite or delete each section naming a deleted prover or
  test (`kernel_verify`, `prove_closure_expr*`, `prove_tail_recursive_universal`, `denote_closure`,
  `debug_assert_has_type`, `proof::tests::fibonacci_*`, "for the chain": about 70-140, 173, 205-232, 304-322 and the fuzzing paragraph at 362-365, CHECKED by grep; list the sections in the commit body); move `types.md` §6.4 (curry typability) there and delete
  `types.md`; the code and TOUR cites point at `docs/proven.md`, the history docs get "(deleted in the commit
  `docs: one prover; types.md folded into proven.md`)" beside the path; drop the `--bench proofs` lines (the bench command list and the `bench_ab.sh` example).
- [ ] `benchmarks.md`: the `--bench proofs` lines and section. The spec and cleanup RC1/RC2 are edited once, in Task 5's last commit.
- [ ] PARKED: delete "A universal proof for a call through a closure-typed variable whose callee is known only at run time" (its provers, and `eval_dyn`, are gone; the gate's per-site classes read such calls, see "Closures of more than one arity in one module"); rewrite, not delete, "A shared
  children walk for `Shape` (AR8)": its what drops `scan_for_closure_calls` and the provers, its evidence names the
  walkers that remain (`jit/compile.rs`, `gate.rs`, `gate/reach.rs`: CHECKED, each matches on `Shape`), so the deferred work is live; rewrite
  "A source-only gate budget", "The gate's time on an operator swap that changes nothing" (its trigger names `kernel_verify`'s path),
  "One piece memo", "A gate budget of 2^25" (add "all 183 stage-3 residue terms fit 2^23 (run
  `2026-12-04-cc-s2-replay23-2`)"; its trigger becomes "a timed verdict on 2^23 at stage-2 cost"), "Stage-2 callee-classes final-review minors" (m4: the 4 terms the cap declines were installed by `prove_closure_expr`; now they are interpreted, and no prover is left to install them); strike one clause in each of "The type system, taken as a whole" (four of its five
  notions are gone: `ArityUse`, the provers' `Denoted`, the kernel `Clo_k` encoding, `calls_a_parameter`; only `typing.rs` remains, so reword the count and recheck its trigger), "A step budget for the JIT's
  evaluation" (the `eval_concrete_dyn` sentence) and "Closure specialisation's V1 and C" (`prove_tail_recursive_universal`
  as the size comparison); add "A hotness-tiered re-gate for over-budget terms" (what: a budget-`NotCovered` term retried
  after N interpreted calls at a larger budget, off the caller's thread; why parked: a new cache state and a thread, own
  plan; trigger: a timed verdict on 2^23, or hot over-budget terms; evidence: run `2026-12-04-cc-s2-replay23-2`).
- [ ] `git grep -nE "kernel_verify|prove_closure|prove_tail_recursive_universal|proof\.rs|universal\.rs|per_instance|denote_closure|denote\.rs|types\.md|--bench proofs|debug_assert_has_type|proof::tests::fibonacci|for the chain" -- .
  ':!docs/superpowers' ':!docs/runs' ':!docs/runs.md'`: only "(deleted in ...)" cites or history prose may remain.
- [ ] `all.sh`. Commit: `docs: one prover; types.md folded into proven.md; PARKED and spec follow stage 3`.

### Task 4: Delete the kernel's scope API (RC2)

**Files:** `crates/tatic-kernel/src/postulates.rs`, `src/tests/scopes.rs` (delete), `src/tests.rs` (its `mod scopes;` line),
`src/tests/theorems.rs`, `src/tests/memo.rs`, `src/hc.rs` (its module comment names `abstract_frees_in`).

- [ ] Move to `tests/theorems.rs` the push tests `push_rejects_an_entry_that_isnt_a_type`,
  `push_rejects_a_postulate_with_a_loose_var`, `push_rejects_a_forward_const` (`push_rejects_a_postulate_with_a_free` is deleted with `scopes.rs`: its variant goes in Task 5); and to `tests/memo.rs` the
  region tests `scoped_escapes_only_when_outermost`, `a_handle_from_a_closed_region_is_dead`,
  `a_dead_handle_prints_as_dead` (they test `expr.rs`'s `scoped` and handles, which live on).
- [ ] Delete from `postulates.rs`: fields `params`, `next_free`, `scopes`; `Scope`, `FreesMemo`, `abstract_frees`,
  `abstract_frees_in`, `Binder`; `open`, `bind`, `close`, `abandon`, `open_ctx`, `check_open`, `infer_open`; the header
  comments' scope paragraphs (rewrite the module doc, which keeps the combinators). `push`'s and `prove`'s closedness checks stay.
- [ ] `tests/theorems.rs`: `an_open_statement_or_proof_is_refused` is built from `open`/`bind`/`abandon` and is the
  only test that `prove` refuses a non-closed statement or proof (`Postulates::prove`): rewrite it as
  `a_loose_statement_or_proof_is_refused` with no scope (`prove(id(ty, var(0), var(0)), refl(a))` and
  `prove(id(ty, a, a), var(0))` are both `is_err()`, `globals.len()` stays 3; no `Free`, so Task 5 keeps it). Delete
  `scopes.rs` (its other 21 tests test only the deleted API) and its `mod` line.
- [ ] Run `cargo build -j 4 --workspace --all-targets`, then (wrapper) `cargo test -j 4 -p tatic-kernel -p church-bv -- --test-threads 4`. Expected: pass. Before the commit,
  grep `crates/tatic-kernel` and `crates/church-bv` for `\bScope\b`, `Binder::`, `abstract_frees`, `check_open`,
  `infer_open` (no stale import or comment remains; `ir_fuzz.rs`'s own `Scope` and `CtxBinder` are unrelated). TOUR
  (a grep finds no scope-API name in it today), `docs/decisions/2026-11-30-a-more-novel-kernel.md` ("keep scopes, `Free` and `check_open`": a dated note, not a rewrite), `all.sh` (the
  old `lemma_param_check` still passes). Commit: `kernel: delete the scope API (its last user, universal.rs, is gone)`.

### Task 5: Delete `Node::Free`, swap the guard, end measurements

**Files:** under `crates/tatic-kernel/`: `src/{expr,spaces,postulates,check,bin,subst,reduce,show,lib}.rs` (the variant and every arm; `postulates.rs`'s `free()` closedness checks;
`spaces.rs`'s `free` column; `check.rs#free_escaped`; `bin.rs`'s `Free` test; the `lib.rs` doc), `src/tests.rs` (the generator),
`src/tests/substitution.rs` (`with_free > 2_000`), `src/tests/typing.rs`, `tests/{kernel_fuzz,kernel_soundness_fuzz}.rs` (their `Node::Free` arms);
`crates/church-bv/src/lemma_cache.rs`; `PARKED.md` ("Unordered binders and
commutative canonical forms": strike the `Free`/scopes/`check_open` clause and the "a `Free` parameter's type depends"
sentence; recheck its trigger); `docs/TOUR.md` (drop the **Free** glossary entry, which cites `check.rs#free_escaped`); new
`scripts/check/one_prover_check.sh` and `one_prover_check_check.sh`; delete `scripts/check/lemma_param_check.sh` and
`lemma_param_check_check.sh`; `CLAUDE.md` (its `lemma_param_check` line becomes the `one_prover_check` line); `docs/decisions/2026-11-30-a-more-novel-kernel.md` (a dated note beside its `lemma_param_check.sh` line).

- [ ] Delete `Node::Free` and its arms (including `postulates.rs`'s `free()` closedness checks in `push` and `prove`);
  the kernel's `src/tests/substitution.rs` and `src/tests/typing.rs` build `Node::Free` terms (cut or rewrite them; `git grep -n
  "Node::Free" -- crates` is empty before the commit); `lemma_cache.rs`'s `free() == 0` assert drops `free()`; drop the TOUR **Free**
  entry. Run `cargo build -j 4 --workspace --all-targets`, then (wrapper) `cargo test -j 4 -p tatic-kernel -p church-bv -p tatic-wasm -- --test-threads 4` (the fuzzers
  included), `tour_check.sh`. Expected: pass. Commit: `kernel: delete Node::Free (no producer since the scope API)`.
- [ ] The guard and its test, on the `lib.sh` `repo`/`want`/`finish` pattern of `lemma_param_check_check.sh`: the test fails
  on a planted `tatic_kernel::check_in` use in `crates/tatic/src/jit.rs`, passes on `CHECK_STACK`, test code, `gate.rs`, `gate/` and a clean tree; run the guard on the real tree; `all.sh` and `all.sh --tests`.
- [ ] End measurements: full suite through the wrapper, `run.ps1 -Kind gate -Name cc-s3-suite -Affinity CFF -Command
  "cargo test -j 4 --workspace --no-fail-fast -- --test-threads 4"`, expected pass. Write "Stage 3 result" into the spec
  with the run ids; mark cleanup RC1 and RC2 done (every hold or not-started line: the status bullet, the "Still open" sentence, both "Held for RC1" paragraphs) and the spec's stage 3 done; set this plan, the spec and `2026-12-03-callee-classes.md` to `status: done`
  after leftovers are in `PARKED.md`. Commit: `check: one_prover_check replaces lemma_param_check; stage 3 result`.

## Not verified

- The census covers the default test set only: ignored tests, the benches (6 terms), the demo's 9 and three REPL
  lines (INFERRED from RC1's first spike) are not in it; Task 1 diffs demo and REPL. The `compile_fuzz` counts after
  Task 1 are read, not run: the 116 installing seeds and the `> SEEDS / 10` floor of `compiled_and_interpreted_agree_on_random_terms` are INFERRED.
- Nothing in this plan was compiled or run (2026-12-05); symbols and callers are CHECKED by grep against this worktree.
