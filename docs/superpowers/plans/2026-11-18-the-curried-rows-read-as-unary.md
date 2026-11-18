---
status: done
---

# The curried rows read as unary: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** a module whose closures are called at more than one arity is made unary in the source by a
certificate-checked curry rewrite, curried dispatch is deleted, and `VERDICTS` reads 37 / 3 / 0.

**Architecture:** `specialise::curry` (D1) rewrites every non-entry multi-binder lambda as an `I`-wrapped chain and emits
the reverse βv trace; `compile_candidate` (D2) tries it on any declined base and keeps it only once `spec_check::check`
accepts the trace; `compile::build` (D3) declines a non-unary mixed-arity module where it set `Curried`, and everything
only curried dispatch used is deleted.

**Tech Stack:** Rust workspace (`crates/tatic`, `crates/tatic-wasm`), the repo's bash guards.

**Spec:** `docs/superpowers/specs/2026-11-17-the-curried-rows-read-as-unary-design.md` (approved 2026-11-18).

## Global Constraints

- Two commits, in the spec's order: Task 1 is commit 1 (curry and its D2 wiring), Task 2 is commit 2 (the decline, the
  deletions, every pin flip and the docs, with the bench pair measured on its working tree before committing).
- Recorded runs (any test or build over about a minute, and every measurement cited in a doc) go through the wrapper,
  called from bash: `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind <kind> -Name <name> -Affinity CFF -Command "<cmd>"`.
  A quick `cargo test -j 10 -p tatic --lib <filter>` in the edit loop needs no wrapper.
- Before each commit: `git diff --stat`, then each of `tour`, `cite`, `size`, `test_placement`, `layout`,
  `stack_literal`, `catch_unwind`, `raw`, `front_matter`, `doc_index`, `script_header` as
  `bash scripts/check/<name>_check.sh < /dev/null`, all passing; commit with explicit pathspecs (include `docs/runs.md`
  for the wrapper's rows); the message ends with the session's `Co-Authored-By` attribution trailer.
- Sizes against the 1000-line limit (`size_check.sh`): `jit/tests.rs` is 822 lines and Task 2 nets about +85;
  `jit/compile/tests.rs` 887, Task 1 adds about 20 and Task 2 removes about 60; `specialise.rs` 616, Task 1 adds
  about 200 (code and tests; see Task 1 Step 1 for the test move).
- A thread that runs the gate uses `tatic_kernel::CHECK_STACK`, never a literal size (`stack_literal_check.sh`).
- Never let python read stdin; no python is needed.
- Signatures used as they are: `specialise::specialise(store: &TermStore, h: Hash) -> Specialised`,
  `Specialised { store: TermStore, term: Hash, trace: Vec<Step> }`,
  `spec_check::check(store: &TermStore, h: Hash, trace: &[Step], claimed: Hash) -> Result<(), CheckError>`,
  `compile::build(store: &TermStore, h: Hash) -> Option<(ir::Module, Vec<Option<Hash>>)>` (`pub(crate)`),
  `compile::try_compile(store: &TermStore, h: Hash) -> Option<CompiledFragment>`,
  `fn compile_candidate(store: &TermStore, h: Hash, sp: Specialised) -> Option<Compiled>`,
  `typing::well_typed(s: &TermStore, h: Hash, arity: usize) -> Option<WellTyped>`,
  `shape::peel(store, h) -> Option<(usize, Hash, bool)>`,
  `proof::gate::gate(table: &Table, store: &TermStore, h: Hash, frag: &CompiledFragment) -> Verdict`.

## Review Focus

Inputs the spec implies but its Checks do not name, most likely first; each is pinned by a test in the owning task.

1. A term that specialises and then needs the curry (base `sp.term`, two traces): installs specialised, agrees with
   `eval`. Task 2, `a_specialised_term_that_needs_the_curry_installs`.
2. A mixed-arity term that is ill typed (`\k. (\f. f 1 + f 1 2) (\a b. a + b + k)`; the final review replaced the
   closed `(\f. f 1 + f 1 2) (\a b. a + b)`, which `specialise` inlines so the curry never ran): the curry makes it compile, `well_typed`
   on `h` declines it, the interpreter answers. Task 2, `an_ill_typed_mixed_arity_term_is_declined_after_the_curry`.
3. The shared `I` at two types (wrapping an `Int -> Int` lambda and a closure-taking one): `well_typed` answers the same
   on `c.term` as on the base. Task 1, in `curry_rewrites_check_and_are_unary`.
4. A term declined for size whose lambda has two binders: the second attempt declines too, `compile_specialised` is
   `None`, no builder bug. Task 1, `a_curried_term_still_over_the_tree_size_is_declined`.
5. The two `curry` declines no Check names: an open base, and a base needing more than `MAX_STEPS` redexes, give
   `None`. Task 1, `curry_declines_an_open_or_oversized_base`.

---

### Task 1: The curry rewrite and its pipeline step (commit 1)

**Files:**
- Modify: `crates/tatic/src/jit/specialise.rs` (new `curry` beside `specialise`)
- Modify (or Create, if the move below triggers): `crates/tatic/src/jit/specialise/tests.rs`
- Modify: `crates/tatic/src/jit/compile.rs` (`compile_candidate`, new `compile_curried`, docs of `compile_specialised`,
  `Compiled.specialised`, `BuilderBug::BadTrace`)
- Modify: `crates/tatic/src/jit.rs` (module header step 1, `Stats.specialised` doc, the typing comment and the proof-step
  comment in `try_install`)
- Modify: `crates/tatic/src/jit/compile/tests.rs` (one test)
- Modify: `crates/tatic/src/proof/tests/baseline.rs` (one test)
- Modify: `docs/TOUR.md` (lines for `specialise.rs` and data-flow step 5), `PARKED.md` (one entry), the spec and this
  plan (front matter)

**Interfaces:**
- Produces: `pub(crate) fn curry(from: &TermStore, base: Hash) -> Option<Specialised>` in `jit/specialise.rs`. On
  `Some(c)`, `check(&c.store, c.term, &c.trace, base)` is meant to be `Ok`.
- Produces: `fn compile_curried(store: &TermStore, base: Hash) -> Option<Compiled>` in `jit/compile.rs` (private).

- [ ] **Step 0:** the spec and this plan `status: active` (committed with this task).
- [ ] **Step 1: Write the failing `curry` tests** in `specialise.rs`'s `mod tests`. A helper
  `curried_checked(s: &TermStore, base: Hash) -> Specialised` unwraps `curry`, asserts
  `check(&c.store, c.term, &c.trace, base) == Ok(())`, asserts `crate::jit::shape::peel(&c.store, c.term).map(|p| p.0)` equals
  `crate::jit::shape::peel(s, base).map(|p| p.0)` (the entry's arity is unchanged; the full path matters, since the
  bare `peel` in this module is `specialise.rs`'s private one), and asserts
  `typing::well_typed(&c.store, c.term, k).is_some() == typing::well_typed(s, base, k).is_some()` with `k` that arity
  (0 when `peel` is `None`). Tests:
  - `curry_rewrites_check_and_are_unary`: for each term below, `curried_checked`, then
    `compile::build(&c.store, c.term).expect("builds").0.unary()`:
    - `test_corpus::inconsistent_arity_runtime_chosen_instance` and `inconsistent_arity_capturing_instance`;
    - the bench pair `samples::curried_dispatch_loop(&mut s, 150)` (an `App`-headed entry; renamed in Task 2);
    - a shared lambda, `(\f g. f 1 2 + g 3 4) (\a b. a + b) (\a b. a + b)`, with `c.trace.len() == 2` (the
      `App`-headed root's `\f g` is not the entry, so it gets its own redex; the two `\a b` copies share one);
    - a plain lambda equal to another chain's link, `(\f g. f 1 2 3 + g 4 5) (\p a b. a + b) (\a b. a + b)`;
    - a `Rec` body equal to a plain lambda, `(\h. h 3 4 + (rec f a b = a + b) 1 2) (\a b. a + b)` (the rec is called
      directly, so the module stays unary);
    - the shared `I` at two types (Review Focus 3), `(\f g. f 1 2 + g 3 (\x. x + 1)) (\a b. a + b) (\a h. h a)`: the one
      shared `I` is applied to `\b. a + b : Int -> Int` and to `\h. h a : (Int -> Int) -> Int`; `c.trace.len() == 3`
      (`\f g`, `\a b`, `\a h`), and `well_typed` is `Some` on `c.term` as on the base.
  - `curry_declines_what_it_cannot_certify`: `curry` is `None` for `\a b. a + b` (no non-entry chain), and for the
    collision term `(\f g. f 1 2 3 + g 4 5) (\p a b. a + b) ((\z. z) (\a b. a + b))`.
  - `curry_declines_an_open_or_oversized_base` (Review Focus 5): `None` for an open base (build
    `\x. (\f. f 1 2) (\a b. a + b + v)` by hand with `v = s.var(9)` under the lambdas), and for a closed base holding
    `MAX_STEPS + 1` distinct two-binder lambdas: `\x. P0 + .. + P256` with `Pi = (\a b. a + b + i) x x` (built in a
    loop). The test first asserts the base has at most `MAX_NODES` distinct nodes, so the decline is the step cap's.
  If the inline block reaches 300 lines (`test_placement_check.sh`), move the whole block, existing tests included, to
  `jit/specialise/tests.rs` (`#[cfg(test)] mod tests;` in `specialise.rs`); no other change to the moved tests.
- [ ] **Step 2: Run, expect a compile error** (`curry` does not exist): `cargo test -j 10 -p tatic --lib -- curry_`.
- [ ] **Step 3: Implement `curry`.** The rewrite is the spike's (`docs/superpowers/spikes/2026-11-17-s2-b-curry-spike.patch`,
  `go` with its memo keyed by `(hash, is_entry)`, the entry's and each `Rec`'s chain peeled by a loop and rebuilt flat,
  every other `Abs` chain of k ≥ 2 as `abs(a1, app(I, abs(a2, .. app(I, abs(ak, body)))))`, `I = to.abs(to.var(0))` one
  node), with these additions, in order:
  1. `None` if `size(from, base) > MAX_NODES` (the existing iterative, capped `size`) or
     `has_free(from, base, 0, ..)`; this is `specialise`'s own entry test, so the recursive passes after it run at
     most `MAX_NODES` deep.
  2. During the rewrite, note any `from` node `App(f, _)` with `f == I`'s hash (hashes are content hashes, equal across
     stores); if one is seen, return `None` (the collision rule, D1's last bullet).
  3. The trace: walk `h''` from the root, iteratively, children before parents (post-order, each node once); reverse
     it; keep every node `App(f, _)` with `f == I`'s hash, each as `Step::BetaV { redex }`. Parents come first, so a
     contraction leaves every later redex's hash intact.
  4. `None` if the trace is empty, longer than `MAX_STEPS`, or `size(&to, h'') > MAX_NODES`. Otherwise
     `Some(Specialised { store: to, term: h'', trace })`.
  Doc comment: what it rewrites, that the trace runs from `h''` back to `base` (the reverse of `specialise`'s
  direction), and the four declines.
- [ ] **Step 4: Run the curry tests, expect pass:** `cargo test -j 10 -p tatic --lib -- curry_`.
- [ ] **Step 5: The census-wide check.** In `proof/tests/baseline.rs`, `every_census_term_curries_to_none_or_a_checked_trace`:
  for every `census()` term (it holds every `samples::corpus()` term), `specialise::curry(&s, h)` is `None` or its
  trace checks against `h` (`assert_eq!(check(..), Ok(()), "{name}")`), whether or not the term compiles. (The test lives
  beside `census`, which `jit/` cannot reach.) Run it: pass.
- [ ] **Step 6: Wire D2.** `compile_curried(store, base)`: `curry(store, base)?`; on `check(&c.store, c.term, &c.trace,
  base)` `Err(e)`, `builder_bug(BuilderBug::BadTrace, || format!(..))` (it panics in debug) naming the curry, `base`,
  `e.step` and `e.reason`, and return
  `None`; on `Ok`, `try_compile(&c.store, c.term)` and `Compiled { frag, specialised: Some((c.store, c.term)) }`.
  `compile_candidate`: in the `Ok(())` arm, after the `try_compile(&sp.store, sp.term)` attempt, return
  `compile_curried(&sp.store, sp.term)` if `Some`; the tail becomes
  `try_compile(store, h).map(|frag| Compiled { frag, specialised: None }).or_else(|| compile_curried(store, h))`.
  The order (specialise, then curry) is fixed: say in a comment that `specialise.rs#reducible` would contract every
  inserted `I` redex.
- [ ] **Step 7: State the claim once, cite it four times.** On `compile_specialised`: the installed module decompiles to
  `t`, and `t ≡ h` by at most two checked βv traces, `h → sp.term` and `t → sp.term`, or `t → h` alone when no
  specialisation applied; not kernel-checked (`docs/related-work/` §37). The `jit.rs` header step 1, the comment at the
  proof step in `try_install`, `Stats.specialised` and `Compiled.specialised` cite it ("see `compile_specialised`")
  instead of restating `h' ≡ h`. `BadTrace`'s doc: "a specialiser or curry bug". The typing comment in `try_install`
  adds: a curried `h''` is typable whenever its base is, since each `I` takes the type of the lambda it wraps and
  `typing.rs#infer` memoises only ground types, so the shared `I` can take two (`curry_rewrites_check_and_are_unary`).
- [ ] **Step 8: Review Focus 4.** In `jit/compile/tests.rs`, `a_curried_term_still_over_the_tree_size_is_declined`: by
  hand, `\x. (\f. T) (\a b. a + b + x)` with `T` the 14-fold doubling of `f x x` (`t = s.app2(f, x, x)`, then
  `t = s.prim(Add, t, t)` 14 times; `f = Var(0)`, `x = Var(1)`), so the tree is over `MAX_TREE_NODES` and the capturing
  argument is not substituted; assert `try_compile` is `None`, `specialise::curry` is `Some` and
  `compile_specialised(&s, h).is_none()` (a `BadTrace` would panic here).
- [ ] **Step 9: Docs.** `docs/TOUR.md`: the `specialise.rs` line names the curry rewrite
  (`crates/tatic/src/jit/specialise.rs#curry`); data-flow step 5 adds that a base that does not compile is curried, its
  reverse trace checked, and compiled once more. `PARKED.md`, under "Proof shapes and compiled evaluation", new entry
  **The minimal curry rewrite set**: what, rewrite only the chains that block `unary()`; why parked, the rewrite runs only
  on terms that would otherwise decline, and a second classification would duplicate `shape.rs#classify`; trigger, a
  timing that shows a rewritten module's saturated calls matter; evidence, the spec's D1 "Searched"; status parked.
- [ ] **Step 10: Full suite, recorded:** `-Kind probe -Name s2-t1-suite -Command "cargo test -j 10 -p tatic -p tatic-wasm --no-fail-fast"`.
  All pass. A failing pin is a term that declined today for another reason and now compiles after the curry, or one
  whose checked `sp.term` did not compile and which now compiles curried from `sp.term` instead of from `h` (the
  spec's base order): stop and report it with its old and new outcome; do not edit the pin.
- [ ] **Step 11: Guards, commit** `feat(jit): curry a declined term in the source, its reverse trace checked (s2 commit 1)`.

### Task 2: The decline, the deletions, the pins and the docs (commit 2)

**Files:**
- Modify: `crates/tatic/src/jit/compile.rs` (`build`, `build_function`, `Combinators`, `CompiledFragment`, module doc,
  translation-validation comment)
- Modify: `crates/tatic/src/jit/ir.rs` (`Dispatch`, `Module.dispatch`, `check`'s arity-0 comment, `check_node`, tests)
- Modify: `crates/tatic/src/jit/lower_wat.rs`, `crates/tatic/src/jit/lower_wat/templates.rs`
- Modify: `crates/tatic/src/proof/gate.rs` (`build`'s `fast`)
- Modify tests: `crates/tatic/src/jit/compile/tests.rs`, `crates/tatic/src/jit/tests.rs`,
  `crates/tatic/src/proof/tests/gate.rs`, `crates/tatic/src/proof/tests/baseline.rs`,
  `crates/tatic/src/proof/tests/toy_table.rs`, `crates/tatic/src/verify/decompile/tests.rs`,
  `crates/tatic/src/testing/ir_fuzz.rs`, `crates/tatic/tests/golden/gate_work_census.txt`
- Modify comments: `crates/tatic/src/jit.rs`, `crates/tatic/src/proof/per_instance.rs`,
  `crates/tatic/src/proof/tests/closures.rs`, `crates/tatic/src/verify/typing.rs`, `crates/tatic/tests/compile_fuzz.rs`,
  `crates/tatic/src/support/samples.rs`, `crates/tatic/benches/execution.rs`
- Docs: `docs/TOUR.md`, `PARKED.md`, `ROADMAP.md`, `README.md`, `docs/proven.md`, `docs/types.md`, doc 36 and a new
  section 42 in `docs/tier-cycle/15-the-jit-and-the-target-machine/`, `docs/tier-cycle/README.md`, the spec and this plan

**Interfaces:**
- Consumes: Task 1's `curry` and `compile_curried`.
- Produces: `ir::Module { entry: Func, combinators: Vec<Combinator> }` (no `dispatch`);
  `CompiledFragment { arity, module, needs_hp_reset, entry_pos }` (no `curried`); the registry field `mixed_arity: bool`
  (renamed from `needs_generic_dispatch`); the sample `samples::mixed_arity_closure_loop(s: &mut TermStore, iters: i64) -> Hash`
  (renamed from `curried_dispatch_loop`, text unchanged).

- [ ] **Step 1: Flip the pins first.**
  - Rename `samples::curried_dispatch_loop` to `mixed_arity_closure_loop` (text unchanged) and its callers (the bench
    group, Task 1's curry test, the old bench pin), so the filter below compiles.
  - `jit/tests.rs`: rename `a_captured_value_through_an_inconsistently_called_parameter_is_declined_for_want_of_a_universal_proof`
    to `a_captured_value_through_an_inconsistently_called_parameter_installs_curried` and
    `a_runtime_chosen_literals_own_instance_is_declined_for_want_of_a_universal_proof` to
    `a_runtime_chosen_literals_own_instance_installs_curried`; each asserts the same answers, `compiled == 1`,
    `specialised == 1`, `interpreted == 0`, `is_kernel_verified(top)`, and agreement with `eval::apply_term` at
    `[-3, 0, 1, 5, 100]` (one `JitEngine` per term). Comments say why: the curry makes the module unary.
  - `baseline.rs`: both rows' `VERDICTS` become `Kind::Accepted`; both `BaseRow`s `installs: true, compiled: 1,
    specialised: 1`, `tree` left at its old value (28, 19) until Step 6 measures it.
  - Delete `proof/tests/gate.rs#a_curried_closure_call_is_not_covered`.
  - `jit/tests.rs`: replace `the_curried_dispatch_bench_pair_is_curried_and_fast` with
    `the_mixed_arity_closure_loop_is_pinned_at_its_measured_outcome` (renamed in Step 7 for the measured outcome): on a
    `CHECK_STACK` thread, `compile_specialised` of `mixed_arity_closure_loop(&mut s, 150)`, then `gate` on its
    specialised term (or `h` when `None`); outside it, a `JitEngine` answers 150. It prints
    `installs specialised verdict` and asserts the expected outcome: installs (`compiled == 1`,
    `is_kernel_verified`), `specialised == 1`, verdict `Accepted` (the gate proves it, not `kernel_verify`).
  - `jit/tests.rs`, `a_rec_value_called_at_two_arities_is_interpreted` (Checks 4, p1's `T5_runtime_chosen_two` source
    from `docs/superpowers/spikes/2026-11-17-s2-p1p2-rec-curry-spike.patch`):
    `\pick. (\f. if 0 < pick then f 100 2 else (\h. h 3) (f 1)) (if 0 < pick then (rec g a b = if a <= 0 then b else g (a - 1) (b + 1)) else (rec g a b = if a <= 0 then b else g (a - 1) (b + 2)))`;
    `compile_specialised` is `None`; a `JitEngine` gives `compiled == 0`, `interpreted == 2` over `pick` in `[1, -1]`,
    each answer equal to `eval::apply_term`.
  - Review Focus 1, `jit/tests.rs`, `a_specialised_term_that_needs_the_curry_installs`:
    `\k. (\u. (\f. if 0 < 1 then f 1 2 else f 1) (\a b. k + a + b + u)) 5`. `specialise` contracts `(\u. ..) 5`
    (non-empty trace), so the curry runs on `sp.term`. Assert `compile_specialised(..).specialised` is `Some` and its
    term is neither `h` nor `specialise(&s, h).term`; `JitEngine` agrees with `eval` at `k` in `[100, -7]` with
    `compiled == 1`. If it does not install, report the verdict rather than weakening the assertion.
  - Review Focus 2, `jit/tests.rs`, `an_ill_typed_mixed_arity_term_is_declined_after_the_curry`:
    `(\f. f 1 + f 1 2) (\a b. a + b)`; `compile_specialised` is `Some` (from whichever base compiles: `specialise`
    substitutes the closed lambda, and that `sp.term` may not compile), and `jit.apply(&s, h, &[])` equals
    `eval::apply_term(&s, h, &[])` with `declined_ill_typed == 1`, `compiled == 0`. If it is `None`, report it: the
    typing gate is then not what declines it.
- [ ] **Step 2: Run them, expect failures:** `cargo test -j 10 -p tatic --lib -- installs_curried the_mixed_arity_closure_loop a_rec_value_called_at_two_arities a_specialised_term_that_needs_the_curry an_ill_typed_mixed_arity verdicts_match baseline_fixture_matches`.
  Expected to fail before Step 3: the two `installs_curried`, `verdicts_match`, `baseline_fixture_matches` (the rows
  still compile curried and decline); the bench-pair pin (it compiles curried from `h`, `specialised == 0`);
  `a_rec_value_called_at_two_arities` (it compiles curried today); `a_specialised_term_that_needs_the_curry`
  (`try_compile` of `sp.term` succeeds curried, so no curry runs). `an_ill_typed_mixed_arity` may already pass (typing
  declines the curried module today too). Record which fail.
- [ ] **Step 3: The decline (D3).** In `build`, `ir::Module { entry, combinators }`; `if module.unary() { nest }
  else if reg.mixed_arity { return None }`. Rename the field and rewrite the comments: `Combinators`' doc (the flag makes
  `build` decline a non-unary module; `curry` then gets the term), `build_function`'s comment, the module doc's
  curried-fallback sentence (a variable called at two arities is in the fragment only in a unary module), and the
  translation-validation comment in `try_compile` (no `Dispatch::Fast` named: a call at the wrong width traps).
- [ ] **Step 4: Delete curried dispatch** (spec D3, "Deleted or rewritten"):
  - `ir.rs`: `Dispatch`, `Module.dispatch`; `check_node` applies the one-arity rule to every `Read` callee and its
    message drops "under Fast dispatch"; the arity-0 comment loses its stage-chain sentence (the rule stays: a lambda
    literal binds at least one argument); tests drop every `dispatch:` field and the `m.dispatch = ..` lines;
    `fast_dispatch_needs_one_arity_per_callee` keeps its rejection half, renamed `an_unknown_callee_is_called_at_one_arity`,
    asserting the new message.
  - `compile.rs`: `CompiledFragment.curried` and its doc.
  - `lower_wat.rs`: the stage0 / `stage_wat` loop, `Lowering.stage0`, `stage_needs_alloc` (`needs_alloc` keeps the
    combinator test alone), the `$s{idx}_{i}` elem entries and `total_table_len`'s stage term (the table is `n` long),
    `table_value` (`pack` pushes `konst(f as i64)`), `dynamic_apply` and the `CallUnknown` `Curried` arm (the `Fast` body
    is the arm), the `env_len(m, idx)` helper, `curried` in the returned `CompiledFragment`, unused imports. Header
    and "Generic closure dispatch" rewritten: a module whose closure calls differ in arity is declined by `build` unless
    unary; the curry rewrite (`specialise.rs#curry`) makes such a source unary. `Func.env_len`, the allocator,
    `push_closure_env`, `pap_env`, `closure_width`, `comb_arity`, `direct_only` and `emit_pap_wrapper` stay.
  - `templates.rs`: `emit_curried_stages`, its two tests, `unpack`, and the module doc's "curried stage chain".
  - `proof/gate.rs#build`: `fast` loses `!frag.curried`; its comment loses "a Fast module" (the `arities.len() <= 1`
    guard stays).
  - `compile/tests.rs`: delete `inconsistent_call_arity_for_a_parameter_now_compiles_via_curried_dispatch` and
    `a_combinator_never_reached_as_a_bare_value_gets_no_stage_chain_even_when_the_fragment_needs_generic_dispatch`
    (and the now unused `inconsistent_arity_parameter` import). Of the four agreement tests, the under-applying one keeps
    its body (its `expect` text loses "via the curried fallback"); the capturing and runtime-chosen ones use
    `compile_specialised(&s, top).expect(..).frag`, same assertions (the capturing one keeps `call $alloc`); the
    saturating one uses `compile_specialised` and keeps only its agreement with `apply_term` (its `$ty2` assertion
    goes). The doc block above them is rewritten for `compile_specialised`. `closure_lines_are_rows` drops
    `assert!(!frag.curried)`. `a_unary_module_nests_every_closure_call_in_the_ir` and
    `a_generic_unary_module_nests_a_four_argument_call_and_stays_fast` assert `widest_unknown_call(&m) == 1` alone; the
    second is renamed `a_mixed_arity_unary_module_nests_a_four_argument_call`, its doc citing `mixed_arity`. The
    `$envtmp` history comment in the PAP regression test names `pap_env`'s old scratch local without the token
    (`$envtmp` must not remain under `crates/`).
  - `jit/tests.rs`: the `!frag.curried` assert in the loop-carried test goes and its comment drops the bench-pair cite.
  - `proof/tests/gate.rs`: `forced_fast` becomes `lowered(src)`, a plain `build` (`.expect("builds")`) and `lower` with
    the sources filled, doc "built and lowered without translation validation"; its three callers use it;
    `a_closure_call_at_another_arity_is_not_covered` drops `assert!(!frag.curried, ..)`.
  - `toy_table.rs` drops `curried: false`; `verify/decompile/tests.rs` drops both `dispatch:` fields.
  - `testing/ir_fuzz.rs`: `entry` loses its `dispatch` parameter, the two `for dispatch in ..` loops and
    `random_module`'s draw go (the seeds' modules shift; the both-error ceiling still holds), messages drop
    `({dispatch:?})`, the tests become `direct_only_combinator_templates_agree` and `closure_templates_agree`, and the
    "under Curried" / `Dispatch::Curried` comments go.
  - `benches/execution.rs`: the group `curried_dispatch_loop`, its doc, and its `criterion_group!` entry.
    `samples.rs`: `two_argument_closure_loop` goes; `mixed_arity_closure_loop`'s doc says what it is (a two-binder
    closure called at two arities by a loop, a dead site making it mixed) and that it is the Checks 4 pin;
    `inconsistent_arity_loop_carried_parameter_loop`'s doc drops "`curried_dispatch_loop` is the curried case now".
  - Comments: `jit.rs` (`kernel_verify` step 3's "curried-dispatch capability"), `proof/per_instance.rs` (header and
    the "recursive use of curried dispatch" line), `proof/tests/closures.rs` (the deleted test's cite: the shape now
    compiles nested, having no closure value), `verify/typing.rs` (dead branches "used in tests"), `compile_fuzz.rs`
    (`inconsistently_called_parameters_still_agree_with_the_interpreter`: its modules have no closure value, so they
    are unary and reach the typing gate; and `gen_goes_wrong`'s "under `Dispatch::Fast`").
- [ ] **Step 5: Check, then run the edit-loop filter:** `cargo check -j 10 -p tatic --all-targets` (benches included,
  no new warnings), then Step 2's command: all pass except the bench pin if its outcome differs (Step 7)
  and `baseline_fixture_matches` on the two rows' `tree` (Step 6 fills it in).
- [ ] **Step 6: Goldens and rows.** `-Kind probe -Name s2-golden -Command "set UPDATE_GOLDEN=1&& cargo test -j 10 -p tatic --lib census_gate_work"`;
  `git diff` of `gate_work_census.txt` shows exactly two added lines (the two rows; 35 to 37) and
  `gate_work_shape.txt` is unchanged. If a row fails the test's `ok`, stated-type or quarter-of-the-cap assert, stop
  and report. Then `cargo test -j 10 -p tatic --lib print_baseline_rows -- --ignored --nocapture` and copy the two
  rows' `tree` into `BASELINE`.
- [ ] **Step 7: Measure the bench pair before committing (Checks 4):**
  `-Kind probe -Name s2-bench-pair -Command "cargo test -j 10 -p tatic --lib the_mixed_arity_closure_loop -- --nocapture"`.
  If it installs specialised through the gate, rename the test `the_mixed_arity_closure_loop_installs_curried_through_the_gate`.
  If it installs another way, pin what was measured and name the test for it. If it does not install, stop: report
  the regression (it installs today through `kernel_verify`) before committing, and on the go-ahead pin it as
  interpreted and add a `PARKED.md` entry with the run id.
- [ ] **Step 8: Deletion is complete (Checks 5):**
  `grep -rnw -e Dispatch -e dynamic_apply -e emit_curried_stages -e needs_generic_dispatch crates/`,
  `grep -rnF '$envtmp' crates/` and `grep -rnE '\.curried\b|curried:' crates/` print nothing
  (`proof/closures.rs#curried_int_ty` is unrelated and does not match).
- [ ] **Step 9: Full suite and fuzzers, recorded:**
  `-Kind probe -Name s2-t2-suite -Command "cargo test -j 10 -p tatic -p tatic-wasm --no-fail-fast"` (all pass;
  `compile_fuzz.rs` asserts `IllFormed`, `Untranslated` and `BadTrace` stay 0) and
  `-Kind probe -Name s2-t2-release -Command "cargo test -j 10 --release -p tatic --lib -- --include-ignored random_well_typed_modules_agree a_trace_the_checker_rejects_falls_back"`.
- [ ] **Step 10: The corpus count, on a throwaway instrument.** Add `eprintln!("S2 decline {h:?}")` at `build`'s new
  `return None` and `eprintln!("S2 curry {outcome} {base:?}")` in `compile_curried` (`none`, `bad`, `declined`,
  `compiled`); run `-Kind probe -Name s2-corpus-count -Command "cargo test -j 10 -p tatic --no-fail-fast -- --nocapture"`;
  count distinct hashes per line kind from the run folder's `err.log` (`grep '^S2 ' | sort -u`). Save `git diff` of the instrument
  as `docs/runs/<date>/patches/s2-corpus-count.patch`, then remove it and confirm `git diff crates/tatic/src/jit/compile.rs`
  shows only Steps 3 and 4.
- [ ] **Step 11: Docs.**
  - New `docs/tier-cycle/15-the-jit-and-the-target-machine/42-the-curried-rows-read-as-unary.md`, heading
    `### The curried rows read as unary (s2, <date>)`: the two rows' landed work counts (the golden lines), the bench
    pair's outcome (Step 7), the corpus count (Step 10), each with its run id and the patch; prose. Its README line
    after section 41's.
  - `docs/TOUR.md`: drop "curried stages" from the `lower_wat` line, "curried dispatch still prints `Raw` lines" and the
    `CompiledFragment::curried` clause from data-flow step 6, and the glossary's **Dispatch** (its cite would break
    `tour_check.sh`); step 6 says `build` declines a non-unary module with a mixed-arity call.
  - `PARKED.md`: "Closures of more than one arity in one module" loses "Only curried code can be `Accepted` at mixed
    arity" and its trigger "a curried reading lands" (curried dispatch is deleted; the guard and `NotCovered` for a
    `Fast` mixed module stay); g1's "Curried dispatch whenever closures may differ in arity" says curried dispatch was
    deleted in s2 and such a module is declined or curried in the source (status stays decided against). New entries:
    **A multi-arity `rec` closure value** (what: such a module declines and runs in the interpreter; why parked: its
    reverse trace needs an eta step; trigger: an eta step in `spec_check`; evidence: section 41 cited by its title, "The
    curried rows read as unary: a spike" (its only heading; `cite_check.sh` must resolve it), and `a_rec_value_called_at_two_arities_is_interpreted`; parked).
    **Cross-function mixed widths under `Fast`** (what, why, witness, trigger as the spec's Docs; evidence:
    `a_closure_call_at_another_arity_is_not_covered`; parked).
  - Fix the old counts and curried-dispatch mentions found by
    `grep -n -i "curried\|Dispatch::Fast\|35 / 5" ROADMAP.md README.md docs/proven.md docs/types.md docs/tier-cycle/15-the-jit-and-the-target-machine/36-what-blocks-the-last-notcovered-rows.md`:
    ROADMAP's v0.12 paragraph gains the s2 sentence (37 / 3 / 0, section 42 by name); README's `lower_wat.rs` row drops
    "curried stages"; `proven.md` and `types.md` say the shape is curried in the source or declined; doc 36's blockers
    C and M and its table row point to section 42 as resolved (dated; history kept). "Curried" as the arrow type
    (`types.md` lines on `Int -> .. -> Int`) stays.
  - The spec and this plan `status: done`.
- [ ] **Step 12: Guards** (`size_check.sh`: lower `compile_fuzz.rs`'s max in `size_allowlist.txt` if it shrank; its
  comment edits must not grow it past that max),
  `git diff --stat`, **commit** `feat(jit): delete curried dispatch; the curried rows read as unary (s2 commit 2)`.

## End-state fit

- `jit/specialise.rs#curry` (new) sits beside `specialise`: the second untrusted, certificate-carrying rewrite. It
  reuses `Specialised` and `spec_check::check`; `verify/` is unchanged and stays independent of it.
- `jit/compile.rs#compile_candidate` and `compile_curried` (new): one pipeline step per base, specialise then curry; the
  claim lives once on `compile_specialised`. It replaces the spike's unchecked `curry_retry`.
- `jit/compile.rs#build` declines a non-unary mixed-arity module where it set `Dispatch::Curried`. Deleted: `ir::Dispatch`,
  `Module.dispatch`, `CompiledFragment.curried`, the stage chains (`emit_curried_stages`, `stage0`, `$s` table entries,
  `table_value`), `dynamic_apply`, `env_len(m, idx)`, `stage_needs_alloc`, the bench group `curried_dispatch_loop` and
  `samples::two_argument_closure_loop`, the curried-only tests, `ir_fuzz`'s second dispatch mode.
- `proof/gate.rs#build`'s `fast` is the width test alone. Docs: section 42 is the one home of s2's measurements; PARKED,
  ROADMAP and doc 36 link to it by name.
