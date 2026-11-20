---
status: done
---

# Partial applications as closures: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** every under-application becomes an exact call through the certified curry rewrite, a new eta step in the
certificate checker proves it, the PAP machinery is deleted, and `VERDICTS` reads 39 / 1 / 0.

**Architecture:** order and rationale: spec, Commits.

**Tech Stack:** Rust workspace (`crates/tatic`, `crates/tatic-wasm`), the repo's bash guards.

**Spec:** `docs/superpowers/specs/2026-11-18-partial-applications-as-closures-design.md` (draft, reviewed 9 rounds).
Its D-sections, Tests and Docs are the source for what each task builds, rewrites and documents; this plan adds only
the order, the test terms and the plan-level choices. The Prototype section holds the measurements.

## Global Constraints

- Recorded runs (any test or build over about a minute) are called from bash:
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind <kind> -Name <name> -Affinity CFF -Command "<cmd>"`.
  A quick `cargo test -j 10 -p tatic --lib <filter>` in the edit loop needs no wrapper.
- Each task writes its tests first and runs them to fail, then implements and runs them to pass. It ends with the full
  suite as a recorded run, `-Kind probe -Name s3-cN-suite -Command "cargo test -j 10 -p tatic -p tatic-wasm --no-fail-fast"`,
  expected to pass. A failure the task does not name is a finding: stop and report it with its old and new outcome,
  and do not edit the pin.
- Before each commit:
  - run `git diff --stat`;
  - run every guard in `scripts/check/` as `bash scripts/check/<name>_check.sh < /dev/null`, all passing;
  - commit with explicit pathspecs, including `docs/runs.md` for the wrapper's rows.
- PARKED entries go under "Proof shapes and compiled evaluation".
- `stats.compiled` counts installs; `stats.interpreted` counts calls.
- In tests, `R2` is `rec f n acc = if n <= 0 then acc else f (n - 1) (n * acc)` (the census rec), `R3` is
  `rec g b c d = if b <= 0 then c + d else g (b - 1) (c + 1) d`, and `I` is written `(\k. k)` in source. `H` is
  `\n. if n == 1000 then (\g. g 9) ((\a. (\k. k) (rec f b c = if b <= 0 then c else f (b - 1) (c + a))) (n + 1) 5) else n * 2`.
- Before a task's first recorded run, `(Get-PSDrive C).Free/1GB` is at least 5; under that, stop and report (LONG_RUNS.md).

## Review Focus

Shapes no task's tests name, most likely first. C5 Step 1 pins each as agreement only (`jit.apply == eval::apply_term`
for every listed input, no `stats` assertion), so a decline is fine and a wrong value is not:
1. A partial application of the rec's own self-reference (not a literal `Rec`, so curry leaves it):
   `rec f a b = if a <= 0 then b else (\h. h b) (f (a - 1))`, inputs `[3, 1]`, `[0, 5]`.
2. A partial application picked by an `If`: `\c. (\g. g 1) (if c > 0 then R2 3 else R2 4)`, c in `[-1, 1]`.
3. One expansion called twice: `\z. (\g. g 1 + g 2) (R2 z)`, z in `[0, 3]`.
4. A partial application made inside a lambda and returned: `\z. (\mk. (mk z) 5) (\u. R2 u)`, z in `[0, 3]`.
5. An R that captures the variable it is also applied to: `\x. (\h. h 1) ((rec f n acc = if n <= 0 then acc + x else f (n - 1) (n * acc)) x)`,
   x in `[-2, 0, 3]` (the lift of a captured `Var` past the new binders).

---

### Task C0: Over-application typing (D4)

**Files:**
- Modify: `crates/tatic/src/proof/closures.rs` (`return_type_of`'s `Greater` arm)
- Modify: `crates/tatic/src/proof/denote.rs` (`denote_closure`'s exact/over tail)
- Create: `crates/tatic/src/jit/over_application_tests.rs` (`jit/tests.rs` is 908 lines), declared in
  `crates/tatic/src/jit.rs` as `#[cfg(test)] mod over_application_tests;` beside `tail_rule_tests`
- Test: `crates/tatic/src/proof/tests/closures.rs`

- [ ] **Step 1: Set the spec and this plan to `status: active`. Write the failing prover tests** in
  `proof/tests/closures.rs`, each through `check_closed_closure_proof(s, h, args, expected)`:
  - `an_over_application_returning_a_closure_with_arrows_left_gets_a_closure_proof`:
    `(\x. (\k. k) (\y. (\p. (\k. k) (\q. (\k. k) (\r. p * 100 + q * 10 + r + y))) x y)) 5 7 3` with `[]` gives 580.
  - `..._with_a_computed_argument_..`: the same with `(x + 1)` in place of the first `x` gives 680.
  - `..._with_a_capture_..`: under `\n.`, with `+ n` appended to the body, `[1]` gives 581.
  - `an_over_applications_closure_result_used_as_a_value_gets_a_closure_proof`:
    `\n. (\f. f 5) ((\a b. (\k. k) (\c d. a + b + c + d)) n 1 2)`, `[10]` gives 18.
- [ ] **Step 2: Write the JIT tests** in the new `jit/over_application_tests.rs`, one per trapping shape, as
  `a_rec_closure_over_applied_by_fewer_arguments_than_its_arrows_agrees_with_eval_{h,l,m}`. The H shape is `H`.
  L uses `(\g. g 8 9)` and `rec f b c d = if b <= 0 then c + d else f (b - 1) (c + a) d`. M has L's rec, `(\g. g 9)`,
  and the extra arguments `(n + 1) 5 6`. For each, one `JitEngine`, and for every `n` in `0..17` and in `[1000]`,
  `jit.apply(&s, h, &[n]) == eval::apply_term(&s, h, &[n])`. Then `jit.stats.compiled == 0` (the width rule declines
  the module, and curry leaves a `Rec` flat), with a comment saying C4 flips it. These pass already: they pin the
  decline. The first prover test panics "expected a Pi type" in debug.
- [ ] **Step 3: Implement D4** in `return_type_of` and `denote_closure`'s tail.
- [ ] **Step 4: Commit** with the docs of spec Docs, C0:
  `fix(proof): type an over-application by the arrows its result has left (s3 C0)`.

### Task C1: Eta step (D2)

**Files:**
- Modify: `crates/tatic/src/verify/spec_check.rs` (`Step`, `check`, a private `mentions_binders` helper, and the
  header "Why βv and nothing more")
- Modify: `crates/tatic/src/jit/specialise.rs` (`replay`)
- Test: `crates/tatic/src/verify/spec_check/tests.rs`

- [ ] **Step 1: Write the tests**, with a helper
  `fn one_eta(s: &TermStore, h: Hash, redex: Hash, claimed: Hash) -> Result<(), CheckError>` beside `one_step`. A
  compile error (no `Step::Eta`) is the expected fail.
  - `accepts_an_eta_step_on_its_exact_shape`: with `R2` closed, `(\h. h 1 2) (\x y. R2 x y)` takes one eta step to
    `(\h. h 1 2) R2`, and the result is `Ok(())`.
  - `rejects_an_eta_step_off_its_shape`: one rejecting case per D2 condition, plus an absent redex and n = 0; each
    `claimed` is the contraction the step would give were it accepted. Only the xi case needs construction: R2's body
    with `acc + x`, built by hand so the free `Var` points at the outer binder.
  - `an_eta_step_over_a_shared_doubling_chain_is_prompt`: R is `rec f a b = t_40`, with `t_0 = a + b` and
    `t_{i+1} = t_i + t_i` (built by hand). One eta step on `\x y. R x y` is `Ok` (it hangs without the memo).
- [ ] **Step 2: Implement D2** (it lists the `BetaV`-pattern sites). Rename the header section "Why βv and η, and nothing more".
  `cargo test -j 10 -p tatic --lib -- spec_check specialise` also passes `the_checker_imports_nothing_but_term`.
- [ ] **Step 3: Commit** with the docs of spec Docs, C1:
  `feat(verify): an eta step for a literal rec in the certificate checker (s3 C1)`.

### Task C2: Curry's replay check (D0a, the βv half)

**Files:**
- Modify: `crates/tatic/src/jit/specialise.rs` (`curry`: delete the guard, narrow the trace filter, add `strip` and the
  comparison)
- Test: `crates/tatic/src/jit/specialise/tests.rs`

- [ ] **Step 1: Write the failing tests.**
  - `curry_keeps_a_base_identity_redex_whose_argument_is_not_a_lambda`: base
    `\x. (\k. k) (x + 1) + (\f. f 1 2) (\a b. a + b)` through `curried_checked`, then `c.trace.len() == 1` (only
    `\a b` is curried). Today's guard returns `None`.
  - `curry_declines_what_it_cannot_certify` (the collision term) stays unchanged and must still pass.
- [ ] **Step 2: Implement D0a;** `strip` tests the pre-strip node: it replaces `App(I, a)`
  when `to.resolve(a)` is an `Abs` before `a` is itself stripped, as the trace filter does. Expect
  `cargo test -j 10 -p tatic --lib -- curry_` and `every_census_term_curries_to_none_or_a_checked_trace` to pass.
- [ ] **Step 3: Commit** with the docs of spec Docs, C2, including its PARKED entry:
  `fix(jit): curry checks its own replay instead of refusing any base I (s3 C2)`.

### Task C3: Scan through captures (D0b)

**Files:**
- Modify: `crates/tatic/src/jit/shape.rs` (`scan_for_closure_calls`, with a `depth` argument and a `HashSet<(Hash, u32)>` memo)
- Test: `crates/tatic/src/jit/shape.rs` (inline `mod tests`) and `crates/tatic/src/proof/tests/closures.rs`

- [ ] **Step 1: Write the failing scan tests** in `shape.rs`'s inline tests:
  - `the_scan_records_a_call_through_a_capture`: parse `\g. (\k. k) (\x. g x)`, peel it to `(1, body, _)`, then
    `infer_closure_arities(&s, body, 1, None).unwrap().get(&0) == Some(&ArityUse::Consistent(1))`.
  - `the_scan_records_a_call_through_a_capture_inside_a_nested_rec`: the same with `(rec f a b = g a b)` in place of
    `\x. g x`; index 0 is `Consistent(2)`.
  - `the_scan_skips_the_self_reference_inside_a_nested_lambda`: the body of
    `rec f a b = (\h. h 1) (\x. f x 1 + f x)` (self-reference at arities 2 and 1, inside `\x`), scanned with arity 2
    and `self_idx = Some(2)`. Index 2 is absent from the result.
  - `the_scan_through_a_nested_lambda_is_prompt_on_a_shared_doubling_chain`: by hand, `\g. (\k. k) (\x. T)`, where
    `T` is 40 doublings of `g x`. It gives `Consistent(1)` for index 0.
- [ ] **Step 2: Write the failing prover tests** in `proof/tests/closures.rs`:
  - `a_parameter_called_only_through_a_capture_gets_a_closure_proof`: `\y. (\g. (\k. k) (\x. g x)) (\z. z) y`
    through `check_closed_closure_proof` with `[4]` gives 4.
  - `a_parameter_called_through_a_capture_at_the_wrong_arity_is_declined`: the twin with `g x 1` makes
    `prove_closure_expr` return `None`.
- [ ] **Step 3: Implement per D0b;** skip the enclosing `rec`'s self-reference only at depth > 0 (a non-saturated self-call at depth 0 stays a
  `VarCall` of `self_idx`, as today). A `Rec` is entered at `depth + k + 1` (its self-reference is one
  more binder than `peel`'s count, as `shape.rs#collect_free_vars` shows).
- [ ] **Step 4: Commit** with the docs of spec Docs, C3: `fix(jit): the closure-call scan follows captures (s3 C3)`.

### Task C4: Expansion (D1)

**Files:**
- Modify: `crates/tatic/src/jit/specialise.rs` (`curry`'s `go` and its trace)
- Modify: `crates/tatic/src/testing/test_corpus.rs` (the shared shapes list)
- Test: `crates/tatic/src/jit/specialise/tests.rs`, `crates/tatic/src/proof/tests/baseline.rs`,
  `crates/tatic/src/jit/tests.rs`, `crates/tatic/src/jit/over_application_tests.rs`

- [ ] **Step 1: The shapes list**, `pub(crate) fn rec_expansions() -> Vec<(&'static str, String, usize)>` (name,
  source, `Step::Eta` count in curry's trace; read by Steps 2 and 3), closed unless stated otherwise. The table is
  written with the shorthand; the function replaces each `R2` and `R3` with its source in parentheses
  (`str::replace`), and the Review Focus test reuses it through a `pub(crate) fn expand_shorthand(&str) -> String`. An eta redex depends only on
  R and n, so the count is the number of distinct (R, n) pairs, and two expansions of one R share a step:

  | name | source | Eta |
  |---|---|---|
  | `value_argument` | `(\h. h 1) (R2 3)` | 1 |
  | `computed_argument` | `\z. (\h. h 1) (R2 (z + 1))` | 1 |
  | `capture` | `\z. (\h. h 1) ((rec f n acc = if n <= 0 then acc + z else f (n - 1) (n * acc)) 3)` | 1 |
  | `capture_of_an_outer_rec_parameter` | `(rec o a b = if a <= 0 then (\h. h 1) ((rec f n acc = if n <= 0 then acc + b else f (n - 1) (n * acc)) a) else o (a - 1) b) 2 7` | 1 |
  | `nested` | `(\h. h 1) ((rec f n acc = if n <= 0 then (\k. k 2) (R2 acc) else f (n - 1) (n * acc)) 3)` | 2 |
  | `closed_inner` | `(\h. h 1) ((rec f n acc = if n <= 0 then (\k. k 2) (R2 3) + acc else f (n - 1) (n * acc)) 3)` | 2 |
  | `r3_k1` | `(\h. h 5 6) (R3 4)` | 1 |
  | `r3_k2` | `(\h. h 6) (R3 4 5)` | 1 |
  | `k0_lambda_body` | `(\g. g 0 3 4) (\u. R2)` | 1 |
  | `k0_inside_an_expansions_r` | `(\h. h 1) ((rec f n acc = if n <= 0 then (\k. k acc 1 2) R3 else f (n - 1) (n * acc)) 3)` | 2 |
  | `k0_base_identity` | `H` without its `if n == 1000` guard, i.e. the `then` branch under `\n.` | 1 |
  | `k0_and_k1_of_one_rec` | `(\f g. f 1 2 + g 3) R2 (R2 4)` | 1 |
  | `a_saturated_spine_beside_one` | `(\h. h 1 + R3 3 4 5) (R2 2)` | 1 |

  The last row uses a different R for the spine so that a wrongly expanded saturated `R3 3 4 5` would add a second
  Eta and fail the count. A 1-binder `Rec` value is never expanded (n ≥ 2 only).
- [ ] **Step 2: Write the failing curry tests** in `specialise/tests.rs`:
  - `curry_expands_every_rec_under_application`: for each `rec_expansions()` row, `curried_checked`. Then the count
    of `Step::Eta` in `c.trace` equals the row's count, and `eval::apply_term` agrees on base and `c.term` (args
    `[3]` where the source has an entry binder, `[]` otherwise).
  - `curry_leaves_what_is_not_an_under_application`: `curry` returns `None` for the entry rec `R2` as the base, for
    `\z. R2 z 4`, and for `(\h. h 3) (rec f n = if n <= 0 then 0 else f (n - 1))` (a 1-binder rec).
  - `curry_keeps_a_base_identity_redex_over_a_rec_partial_application`:
    `\n. (\g. g 9) ((\k. k) (R2 (n + 1)))` through `curried_checked`, with one `Eta`. Also a base `I R2` (bare R)
    through `curried_checked`.
  - `curry_declines_a_base_that_holds_an_expansions_eta_redex`: `curry` is `None` for
    `\p. (\h. h 1 2) (\a b. R2 a b) + (\h. h 3 4) R2`. The control,
    `\p. (\h. h 1 2) (\a b. R2 b a) + (\h. h 3 4) R2`, gives `curried_checked` with one `Eta`. A base
    `\p. (\h. h 1 2) (\a b. R2 a b)` (an eta shape, no expansion) still curries through `curried_checked`, with
    `BetaV` steps only and no `Eta`.
  - `curry_output_is_typed_whenever_its_base_is`: `well_typed` is `Some` on base and on `c.term` for
    `test_corpus::a_pap_of_a_self_recursive_combinator` (arity 0), for the `k0_base_identity` row (arity 1), and for `k0_lambda_body`. It is the
    cite for the typing note in the docs.
  - `curry_declines_expansions_past_the_step_cap`: `\x. P0 + .. + P128`, with
    `Pi = (\h. h 1) (Ri x)` and `Ri` R2 whose base case is `acc + i` (built in a loop; 129 × 2 steps > 256). First
    assert the base has at most `MAX_NODES` distinct nodes. Then `curry(&s, h).is_none()`, and
    `compile_specialised(&s, h)` returns without a panic.
- [ ] **Step 3: Write the mutation test** in `baseline.rs`,
  `every_mutated_curry_trace_is_rejected_unless_it_reorders_the_same_steps`. For every `census()` term and every
  `rec_expansions()` source whose curry is `Some(c)`, build these mutants:
  - drop each step;
  - swap each adjacent pair;
  - retarget each `Eta` to every other node hash of the trace's redexes and to `c.term`.

  `check(&c.store, c.term, &mutant, base)` must be `Err`, unless the mutant is a permutation of `c.trace`. Report the
  count of mutants and of accepted reorderings in the assertion message. In `every_census_term_curries_to_none_or_a_checked_trace`,
  add the two PAP rows to the list that must curry.
- [ ] **Step 4: Flip the JIT pins.**
  - Rename `jit/tests.rs#a_rec_value_called_at_two_arities_is_interpreted` to
    `a_rec_value_called_at_two_arities_installs_curried`. It asserts `compile_specialised(..).is_some()`, agreement
    at `pick` 1 and -1, and `(compiled, interpreted) == (1, 0)`. Its doc stops citing PARKED.
  - The three C0 JIT tests assert `jit.stats.compiled == 1` and `jit.stats.interpreted == 0`, and keep their
    agreement loop.
  - Run `cargo test -j 10 -p tatic --lib -- curry_ curries installs_curried agrees_with_eval`: expect a fail.
- [ ] **Step 5: Implement D1 in `go`, with its trace and the eta loop on C2's stripped term.** Plan-level facts:
  - The loop works on the current term, never on hashes from construction. Curry records each expansion's `(R*, n)`,
    with `R*` the `strip`ped R after its own inner expansions are contracted (innermost-first leaves exactly that;
    the raw R, with its `I`s and inner expansion, no longer occurs by then; the `nested` and `closed_inner` rows
    test it). Only a redex of a recorded `(R*, n)` is contracted, by hash with replace-all as the checker does
  (`spec_check.rs#replace_all`), so a base-resident `\a b. R a b` of the same hash is contracted too, the comparison
  with `base` fails and curry declines (`curry_declines_a_base_that_holds_an_expansions_eta_redex`).
  - The contraction is a new `fn lower(s: &mut TermStore, r: Hash, by: u32, depth: u32, memo: &mut HashMap<(Hash, u32), Hash>) -> Hash`
    beside `lift` in `specialise.rs` (its inverse: R* shifted down by n). Its caller `debug_assert!`s the D2
    preconditions before calling it (n leading binders, the `App`^n spine in order, a literal `Rec` of n binders, R*
    free of the xi), per decision c2.
    As built (history; a C4 fix round deleted `lower`): `jit/specialise.rs#contract` replaces the redex by R* itself,
    and its `debug_assert!(eta_shape(..))` carries the D2 check; a release build has no lowering function.
  - The C2 comparison runs on the term after the loop; the `MAX_STEPS` and `MAX_NODES` declines count the whole trace.
  - Expect the Step 4 filter and `cargo test -j 10 -p tatic --lib -- spec_check baseline` to pass. The full suite
    moves no `BASELINE` or `VERDICTS` row (the arm still compiles the PAP rows first).
- [ ] **Step 6: Commit** with the docs of spec Docs, C4:
  `feat(jit): curry expands a rec under-application, its eta steps checked (s3 C4)`.

### Task C5: The cut (D3 and Tests)

**Files:**
- Test and comment sites: spec Tests and Docs, C5.

- [ ] **Step 1: Write the new tests first.**
  - `proof/tests/closures.rs`, `the_prover_declines_a_raw_root_ending_in_a_rec_partial_application`: for the seven
    shapes of the `s3-r8-final-attack` run (the census PAP row and its capturing twin; `(\g. g 1) (R2 3)`,
    `(\g. g 5 6) (R3 4)`, `(\g. g 6) (R3 4 5)`, `(\g. g 9) (R3 4)`, `\z. (\g. g 1) (R2 z)`; the spec's D3 does not
    list them), `prove_closure_expr` is `None`. The saturated
    `(\g. g 1 2) R2` proves through `check_closed_closure_proof` with `[]` and gives 2.
  - In `jit/over_application_tests.rs`:
    - `the_uncurried_over_application_sources_install_and_agree`: for
      `\n. (\x y. (\p q r. p * 100 + q * 10 + r + y + n) x y) 5 7 3` and the computed variant `(x + 1)`, with
      `[1]` and `[0]` respectively, `jit.apply == eval::apply_term` and `compiled == 1`.
    - `a_rec_partial_application_with_a_failing_argument_agrees_with_eval`: `\z. (\g. g 1) (R2 (10 / z))`, for z in
      `[0, 2]`, `got == want || (got.is_err() && want.is_err())` (the rule of `proof/tests/gate.rs#applies_like_eval`: the JIT
      traps where eval says `DivByZero`; the x-chain must evaluate `ei'` once, before the closure is made), then
      `compiled == 1`.
  - In `jit/tests.rs`, `the_review_focus_shapes_agree_with_eval`: the five Review Focus shapes through `expand_shorthand`, one `JitEngine` each,
    agreement only. They pass before the cut too; the cut must keep them passing.
- [ ] **Step 2: Cut** per spec D3, plus the `testing/ir_fuzz.rs` fixture and generator branch.
- [ ] **Step 3: Rewrite the tests** in the spec's Tests section (Rewritten, Renamed, Deleted). The decompile mutation
  floor becomes `applied >= 190`.
- [ ] **Step 4: Rows, then goldens,** per spec Tests, "Regenerated and renamed".
  - First the pins: flip the two PAP `VERDICTS` rows to `Accepted` and regenerate the two PAP `BASELINE` rows
    (`tree` from `print_baseline_rows`), because `census_gate_work` skips other rows. These are expected pin moves.
  - Then regenerate with `-Kind probe -Name s3-c5-golden -Command "set UPDATE_GOLDEN=1&& cargo test -j 10 -p tatic --test golden_wat --lib -- golden_wat census_gate_work"`
    (both golden tests and the census one; a single filter would skip the new `tests/golden/*.wat`), then review
    `git diff crates/tatic/tests/golden` against spec Tests, "Regenerated and renamed".
- [ ] **Step 5: Verify.** Run `-Kind probe -Name s3-c5-bench-build -Command "cargo bench -j 10 -p tatic --no-run"`; it
  builds. Run the spec's C5 one-off `rg` (spec, Commits 5); it finds nothing.
- [ ] **Step 6:** lower `compile_fuzz.rs`'s max in `size_allowlist.txt` to its new `wc -l` (1139 today). Commit with the docs
  of spec Docs, C5: `feat(jit): delete the partial-application wrapper; every PAP compiles curried (s3 C5)`.

### Task C6: Docs

**Files:** the spec's C6 Docs bullet; the new finding is
`docs/tier-cycle/15-the-jit-and-the-target-machine/43-partial-applications-as-closures.md` with its index line after
42's in `docs/tier-cycle/README.md`.

- [ ] **Step 1: Do the spec's C6 Docs bullet** (section 43, its README index line, both PARKED entries), adding this
  plan's suite rows (`s3-c0-suite` .. `s3-c5-suite`) to section 43; the spec's Prototype section becomes a link to it.
  Then grep `PARKED.md`, `ROADMAP.md`, `docs/TOUR.md` and `docs/tier-cycle/README.md` for
  `MakePap|Combinator::Pap|pap_ref|LitLambdaPartial|partial-application wrapper|multi-arity` and fix or mark as history
  what is stale; the guards do not catch stale prose.
- [ ] **Step 2: `docs/runs.md`.**
  - Add rows for the `2026-11-18-s3-*` raw folders that have none (for example `s3-S2-*`). Find them by listing
    `%LOCALAPPDATA%\claude-runs\tatic\2026-11-18-s3-*` against the table.
  - Close a row whose `run.json` has no `end` per RUNS.md "Finding and closing".
- [ ] **Step 3:** set the spec and this plan to `status: done`. Run the guards (`cite` and `doc_index` matter here) and
  commit `docs: s3 partial applications as closures, finding 43 and the run rows (s3 C6)`.

## End-state fit

As the spec's End-state fit, one row per task: C0 D4, C1 D2, C2 D0a, C3 D0b, C4 D1, C5 D3 (prover, compiler, the
one-variant enums). Plan-only placements: `rec_expansions` and `expand_shorthand` in `testing/test_corpus.rs` (C4),
`over_application_tests.rs` (C0). Guards: none, see the spec; C5's one-off `rg` is the check.

