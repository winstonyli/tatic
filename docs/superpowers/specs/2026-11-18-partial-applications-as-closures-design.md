---
status: active
---

# Partial applications as closures

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. After s2, 37 of 40 census rows are `Accepted`, 3 are
`NotCovered` and none are `Rejected` (`proof/tests/baseline.rs#VERDICTS`). Two of the three are the PAP rows,
`a_pap_of_a_self_recursive_combinator` and `a_pap_of_a_capturing_self_recursive_combinator`, whose blockers P, M and N
all sit in the partial-application wrapper (`docs/tier-cycle/README.md`, "What blocks the last NotCovered rows"). The
third, `open_redex_probe`, has a free variable and stays `NotCovered` by design.

Decision x1 (2026-11-18) takes neither the wrapper as a record nor a specialiser that erases a once-used PAP (spike
n2, which left a run-time PAP `NotCovered` and put validity in the specialiser). Instead the certified source rewrite
that s2 added (`jit/specialise.rs#curry`) makes every under-application an exact call, a new eta step in the
certificate checker proves the rewrite, and the PAP machinery is deleted (D3). Both PAP rows move to `Accepted`, so `VERDICTS` reads 39 / 1 / 0.

Decision a1 (2026-11-18) adds the two fixes the cut needs to cost no coverage. With the PAP arm gone, every term it
compiled must take the curry route, and the over-application fuzzer shows that route has two older gaps (D0a, D0b).
Both are fixed in s3, each in its own commit before the cut. A third, older defect the spike found on the same route,
a prover panic (D4), is fixed first.

Decisions x1 and y1 of 2026-11-19 (a later list than the x1 above) moved the closure-width rule to main (`c3ea506`), so s3 adds no width check.

## What is already there (surveyed 2026-11-18, at `6bdf3f8`; the width rule at `48754be`)

- **The curry rewrite** (s2). `jit/specialise.rs#curry(from, base)` rewrites every multi-binder `Abs` chain below the
  entry's own binders, `\a1 .. ak. e`, to `\a1. I (\a2. I (.. \ak. e))` with one shared `I = \z. z`, and returns a
  trace of `Step::BetaV` contractions, one per inserted `I` redex, parents first, from the rewritten term back to
  `base`. It returns `None` when the base applies `I` anywhere, and has no check of its own that the trace reaches
  `base`. `jit/compile.rs#compile_candidate` tries specialise (a forward trace), then `try_compile`, then the curried
  specialised term, then the source, then the curried source; `compile_curried` checks a curry trace with
  `spec_check::check(&c.store, c.term, &c.trace, base)`. The entry's chain and every `Rec` chain stay flat.
- **What a PAP is to the compiler.** `jit/shape.rs#classify` reads an application spine whose head is a literal `Abs`
  or `Rec` of arity n (`peel` merges every leading binder) and has k < n arguments as `CombinatorCall { arity: n,
  args: k }`. `jit/compile.rs#build_node`'s `Less` arm registers a partial application and emits `MakePap`; the
  lowering emits the wrapper as text (`jit/lower_wat/templates.rs#emit_pap_wrapper`). The gate cannot read text, so a
  module holding a PAP is `NotCovered` (blocker P). `specialise` contracts a PAP whose head is an `Abs` and whose
  arguments pass its value policy (`reducible`); a `Rec` head is never a βv redex.
- **The checker.** `verify/spec_check.rs#check` replays `Step::BetaV { redex }` contractions by hash (`replace_all`
  rewrites every occurrence) under `MAX_STEPS` and `MAX_NODES`, from a closed source, and accepts only when the
  replay ends at `claimed`. Its helpers memoise on (hash, depth), so its work is linear in distinct nodes. It imports
  nothing from the crate but `lang::term` (a test enforces it).
- **The closure-call scan.** `jit/shape.rs#infer_closure_arities` (via `scan_for_closure_calls`) records, per
  variable, the arity at which it is called, and stops at a lambda used as a value. Since `c3ea506` only the prover
  and `jit.rs#calls_a_parameter` read it.
- **The width rule** (`c3ea506`, `48754be`). `jit/ir.rs#flow_widths_agree` unions value slots along every flow:
  parameters, captures, `If` results, known-call arguments and returns, `MakePap`, and unknown calls through two shared
  classes. A closure value seeds its arity; a `CallUnknown` demands its argument count on its callee's class.
  `jit/compile.rs#build` declines a module whose class holds two widths, and `compile_candidate` then tries curry.
  It replaced `mixed_arity` and the `VarCall` width check. It fixed a live trap (`jit/tests.rs`,
  `a_width_two_closure_reaching_a_width_one_call_through_a_flow_does_not_trap`).

## Prototype (2026-11-18)

Measured in a throwaway worktree rebased onto `6bdf3f8`, as flag-toggled states of one tree, not as built commits
(runs `2026-11-18-s3-*`). This section is their home until C6's finding section takes them over (Docs). The block fuzz is `over_application_block_terms_..` per seed: installed / compiles without a proof / does not
compile, of 300.

| state | lib failures | `compile_fuzz` | block fuzz |
|---|---|---|---|
| arm kept, C1 to C4 code | 0 | 7 / 7 | 300 / 0 / 0 |
| PAP arm and prover arms off by flag, before the Tests rewrites | 17 | 6 / 7 | 300 / 0 / 0 |
| D3 deleted, Tests applied (C5), D4, the width rule, k = 0 (spike branch `s3-q2` at 9fa48d4, deleted 2026-11-19; runs `s3-a1-*`) | 0 (392 pass) | 7 / 7 | 300 / 0 / 0 |

- With the arm kept no `BASELINE` or `VERDICTS` row moves: the arm compiles these terms before curry runs. With it
  off exactly the two PAP rows move, every census curry trace checks, no fuzz trace is rejected, and z1's tests pass.
  The block fuzz holds no `Rec` PAP, so its 300 / 0 / 0 is D0a's and D0b's; the expansion is exercised by the two PAP
  rows and its own tests.
- At C5 every rewritten test in Tests keeps a kernel-checked closure proof; the golden specialised list holds five
  terms and the bench build passes. The deletion was 579 non-test lines, 96 added (mostly the `Combinator` collapse),
  measured before the width rule (whose `Pap` arms D3 also deletes).
- The largest curry trace over every fuzz term is 49 steps and 502 nodes, against `MAX_STEPS` 256 and `MAX_NODES`
  4096. The random-term fuzz, proving `compile_specialised`'s term (Tests), gives 255 universal proofs over 1000
  seeds, none missing, and compiles one seed (703) the arm declined. The curry-trace mutation test (Tests) makes 180
  mutants; `check` accepts 6, all reorderings of the same steps.

## Design

### D0. The two curry-route gaps (decision a1)

Both gaps predate s3; the PAP arm hid them, since the terms it compiled never reached curry.

**D0a. Curry declines exactly when its own replay misses `base`.**

With the arm off and s2's guard kept, 111 of the block fuzz's 300 terms do not compile (189 install). They fail at
`compile_candidate`'s last fallback, the curried source: their specialised term does not compile (97 put an `if` in
head position, `(if c (\..) (\..)) x`; 14 keep `I e` with `e` not a value, which no βv step contracts), the source
holds a PAP, and curry refuses the source because it applies `I`. That guard exists because a base node sharing a
hash with an inserted redex would be contracted too, so the trace would not end at `base`.

The guard is replaced by the condition it approximates. Curry replays its own trace (`strip` removes every inserted
`I` redex, as the `BetaV` steps do by `replace_all`) and returns `None` unless the replay ends at `base`. Its trace
filter treats only `App(I, Abs ..)` as inserted, since curry keeps the constructor of every node that is not a lambda
chain; so a base `I e` with `e` not an `Abs` is kept and certifies, including `I (R e1 .. ek)` of a PAP curry
expands and `I R` of a bare R, and a base `I (\..)` is stripped with the rest and declines. For the βv half the check is exactly "the base
holds no `App(I, Abs ..)`". s2's collision case still declines (`curry_declines_what_it_cannot_certify`). The trusted
checker re-checks every trace; curry's own check turns a trace that misses `base` into a decline rather than a
`BadTrace`. C4 extends the same replay with D1's eta loop.

Searched:

- No curry check, letting `compile_curried` treat the checker's rejection as a decline. Dropped: that rejection is
  the `BadTrace` builder-bug detector, which panics in debug and test builds, so a curry bug would read as a
  decline; curry's own check keeps the detector meaning "curry is wrong".
- A guard narrowed to `I (\..)`: measured, it declines the same bases on every test, census and fuzz term, so it
  would be a second rule for one condition.
- A marker absent from the base: parked (Docs).
- Contracting the base's own `I` redexes first. `specialise` already does it for value arguments; for a computed
  argument no βv step exists.

**D0b. The closure-call scan follows captures.**

With the arm off, D0a in and D0b out, 220 of the 300 compile but get no proof (80 install). Minimal case:
`\y. (\g. I (\x. g x)) (\z. z) y`. The scan stops at the lambda `\x. g x`, so `g` has no call site and is typed `Int`
while a closure flows in; the nested lambda's capture is typed `Int` and `arg_denotation` declines.

The scan also walks lambdas (in value position and as call roots) and `Rec`s, with a binder depth (the dual of
`free_vars`), and records a call `Var(j) a1 .. ak` with j ≥ depth as a call of outer variable j - depth at arity k;
it skips the enclosing `rec`'s self-reference at depth > 0, while a non-saturated self-call at depth 0 stays a
`VarCall` of `self_idx`, as today (decision e1 of 2026-11-19). It memoises on (hash, depth), as the
checker's helpers do, so a shared doubling chain inside a nested lambda costs linear work. Its readers are unchanged, and what
they read is now right:

- the prover's parameter and capture typing (`param_types_for` and `prove_closure_expr` in `proof/closures.rs`, also
  read by `proof/per_instance.rs`, and `proof/universal.rs`) types the parameter from its nested calls; `capture_sig`, `register`, `build_env_expr` and `call_ref` read that
  context unchanged. The walk builds and denotes no nested body, so "a capture of a capture never arises" still
  holds. `per_instance`'s instance proof, which declines a typed top parameter, declines more terms (sound);
- `jit.rs#calls_a_parameter` sees calls through captures (conservative: it gates `kernel_verify` on more terms).

Searched:

- Widening z1's flow-in typing (`param_types_at`) to captured-only parameters. Dropped: it needs a known argument at
  every call, does nothing for entry and tail-recursive parameters, and adds a second typing rule beside the scan.

### D1. Curry leaves no under-application

An `Abs`-headed PAP that survives `specialise` is a saturated call after curry's split (`(\p. I (\q. e)) a` saturates
arity 1; with two or more arguments it is an over-application, typed by D4), but curry keeps a `Rec` chain flat, so a `Rec`-headed PAP is the one under-application left. Curry also
rewrites each `Rec`-headed under-application `R e1 .. ek` (R a literal `Rec` with n ≥ 2 leading binders, 0 ≤ k < n, the
spine read as `jit/shape.rs#classify` reads it; at k = 0, R is not the entry) to

    (\x1 .. xk. I (\y1. I (.. I (\ym. R↑ x1 .. xk y1 .. ym)))) e1' .. ek'

with m = n - k, `R↑` = R (rewritten) lifted past the n new binders, and `ei'` the rewritten arguments. The x-chain is
flat and saturated by its k arguments; the y-chain is the curried closure, one `I` per binder, which the compiler,
the prover and the gate already read. At k = 0 there is no x-chain: the expansion is `I (\y1. ..)` (decision a1 of
2026-11-19: without that `I`, `peel` would merge `\y1` into an enclosing lambda or `Rec` chain). Without
k = 0 a width-n `Rec` value sits beside curry's width-1 calls, the width rule declines the module and it is
interpreted (`jit/tests.rs#a_rec_value_called_at_two_arities_is_interpreted`); in the spike, k = 0 moved no fuzz or
census term.

The trace: the `BetaV` steps on every inserted `I` redex (parents first, deduplicated, as today), then `Step::Eta`
steps. Contracting an expansion's `I`s leaves `\x1 .. xn. R↑ x1 .. xn`. The eta step contracts that to `R`, leaving
`R e1 .. ek`. Curry repeatedly contracts an occurring expansion that contains no other occurring one, until
none occur; this covers an inner expansion inside an outer one's `R↑`, and a redex can appear twice in the trace when
a contraction re-exposes it. The eta preconditions (D2) hold by construction (curry rebuilds a `Rec` with its binder
count and lifts R past the new binders); curry's `lower` of a contracted expansion checks them with `debug_assert!`
(decision c2 of 2026-11-19), and `check` rejects a release-build trace that breaks them (D2). A base that
already holds an expansion's eta redex declines.

Searched:

- Expanding `Abs` heads too. Dropped: it lost an install in the prototype (the expanded candidate compiled first and
  was unprovable).
- A separate expansion pass before curry, with its own let-form `(\x1 .. xk. \y1 .. ym. R x y) e1 .. ek`. Dropped:
  `peel` merges the two chains, so the let-form is a PAP again; breaking it needs curry's `I` anyway.
- Expansion before `specialise`. Dropped: for a computed argument the PAP comes back.
- An `Eta` step without a redex that contracts every eta-expansion in one pass. Dropped: it removes curry's ordering
  loop but moves a traversal into the trusted checker.

### D2. The eta step

`Step::Eta { redex }`, in `verify/spec_check.rs` beside `BetaV`. `redex` is `\x1 .. xn. R x1 .. xn`: exactly n
leading binders, then `App^n(R, Var(n-1), .., Var(0))` in that order, where R is a literal `Rec` whose inner term has
exactly n leading binders (n ≥ 1) and R uses none of the xi, both checked under the file's memo and import rules. It
contracts, everywhere it occurs, to R shifted down by n.

Soundness under call by value (`eval.rs`): R and the lambda are both closures, made with no effect, and applied to n
values each binds the same n parameters and runs the same body (R unrolls once, as it would in the base). So the two
are observationally equal in every context, as for `BetaV`, and the checker never unfolds a `Rec`. The head must be a
literal `Rec`: an `Abs` head is never expanded, and a `Var` may hold an `Int`. η is not a β step, so no sequence of
`BetaV` steps can express it.

The irrefutable `Step::BetaV` patterns become matches: `check` itself, `jit/specialise.rs#replay` (a `for` pattern;
it returns `None` on an `Eta`, staying a replay of specialisation traces), and the retarget mutation in
`verify/spec_check/tests.rs`.

Searched:

- A general value-eta (`\x1 .. xm. M x1 .. xm` with M = `R v1 .. vj`, j + m ≤ n, `Abs` heads; the single-binder eta
  is its m = 1 case). Dropped: curry emits only j = 0, m = n, `Rec` heads, and the extra conditions only enlarge the
  trusted checker.

### D3. The PAP machinery is deleted

`jit/compile.rs#build_node` returns `None` for an under-applied `CombinatorCall`, so `try_compile` declines a PAP and
the compile path reaches the gate PAP-free by construction. `jit.rs#try_install` proves `Compiled.specialised` when
set, so the prover too sees only terms that compiled. If curry declines, the term is interpreted, as any decline is.

Deleted:

- compiler: `ir::Combinator::Pap`, `ir::Node::MakePap` and their arms in `ir`'s checks, `unary()` and the width
  rule's `Flow` (its wrapper slots and the `MakePap` edges, and the `MakePap` case of its unit test);
  `register_partial_app`, `pap_index` and `PendingCombinator` with its `kind` vector in `jit/compile.rs` (every entry
  would be `Literal`, so the hashes are all that remain); `direct_only`'s PAP roots, `Lowering::pap_env`,
  `comb_arity` and the `Pap` arms of the module loop and `needs_alloc` in `jit/lower_wat.rs`;
  `jit/lower_wat/templates.rs#emit_pap_wrapper`; the `MakePap` arm of `verify/decompile.rs`.
- prover: `pap_ref`, `ClosurePostulates::pap_pos`, `AppShape::LitLambdaPartial` in `proof/closures.rs`, and its arm
  in `proof/denote.rs`; the `Less` arms of `app_shape` and `return_type_of` return `None`. Called directly on a raw
  root that ends in a `Rec` PAP, the prover declines (measured on seven shapes; the one that proves is saturated).
- `ir::Combinator`: with `Pap` gone it has one variant and collapses to the `Func` it wraps, as s2 removed its
  one-valued enum; every `Combinator` site follows (`jit/ir.rs`, `jit/compile.rs`, `jit/lower_wat.rs`,
  `verify/decompile.rs`, `testing/ir_fuzz.rs` and their tests).

Kept: the `Option` in `build`'s sources and the gate's "has no source term" arm (a text slot still has no source;
their doc comments stop naming the wrapper), `value_arity`, `register` and over-application (a curried `(\x. I (\y. ..)) a` is a saturated call returning a
closure, read through the exact path and z1's typing).

Searched:

- Keeping the PAP arm as a fallback for terms curry declines. Dropped: it keeps blockers P, M and N alive for exactly
  the terms that are hardest to prove, and D0 removes the coverage reason.

### D4. An over-application is typed by the arrows its result has left

`proof/closures.rs#return_type_of` types every over-applied `CombinatorCall` as `Int` ("over-application's own
dispatch is always Int"). When the saturated call returns a closure with more arrows than there are extra arguments,
that is short: in `(\x. I (\y. (\p. I (\q. I (\r. ..))) x y)) 5 7 3` the body of `\y. ..` is typed `Int`, the root's
value arity comes out 2 instead of 3, and `proof/denote.rs#denote_closure`'s over-application tail, which assumes the
extra count equals the result's arity, builds an ill-typed application: the debug type assertion panics ("expected a
Pi type"), and a release build declines when the kernel rejects it. A direct `prove_closure_expr` call panics on such
terms at `6bdf3f8`, with no curry involved; the JIT reaches them by other routes, but the cut moves every PAP term
onto the curry route.

`Clo_m` is a flat Pi chain (`value_arity`), so each extra `Int` argument peels one arrow. `return_type_of` types an
over-application as the saturated result's `Clo_m` less the extra count (`Int` at zero), from the same
argument-driven types as an exact call, and has no type for an `Int` result or more extra arguments than arrows;
`denote_closure`'s tail denotes `Clo_{m-extra}` or `Int` to match (net 11 lines, 5 of them comments). The terms prove, closures
returned by an over-application and used as values prove, all agree with `eval` (17 inputs up to 2^33, runs s3-r7 and s3-r8), and no census row
moves.

The short type also hid a width mismatch: a `Rec` closure over-applied by fewer arguments than it has arrows reached
a `CallUnknown` of another width. The width rule (`flow_widths_agree`) declines that module, and curry installs it
from C4 (D1, k = 0).

Searched:

- Declining in the tail when the extra count differs from the result's arity (five lines). Dropped: it patches one
  reader of the short type, the terms then fail to prove for no reason the kernel holds, and it leaves the compiler
  emitting a call that traps, guarded only by the prover happening to decline.

### Tests

At C5 these fail or stop compiling; each is handled by name.

- **Prove the pipeline's term, or the curried form.** Each takes its term from `compile_specialised` and keeps its
  assertions; where the specialiser reduces the term to arithmetic it proves a hand-written curried form instead,
  so it keeps closure-proof coverage. In `jit/compile/tests.rs`: `partial_application_of_a_literal_lambda_compiles`,
  its capturing twin, and the frozen seed-2117 term (`a_pap_wrappers_own_supplied_argument_..`, renamed; its -370
  result stays as the nested-argument regression). In `proof/tests/closures.rs`:
  `a_partially_applied_self_recursive_combinator_used_as_a_value_gets_a_closure_proof`,
  `partial_application_of_a_capturing_self_recursive_combinator_gets_a_closure_proof` and
  `a_closure_reached_only_through_a_further_saturated_call_gets_a_closure_proof` (the pipeline's term);
  `a_partially_applied_literal_lambda_used_as_a_value_gets_a_closure_proof`, its mixed-parameter-type twin,
  `a_partially_applied_capturing_literal_lambda_used_as_a_value_gets_a_closure_proof`,
  `an_over_applied_partial_application_root_gets_a_closure_proof` and its two-argument twin (a curried form; the
  twin's is curried in the callee only, see PARKED in Docs); and `if_branches_with_different_pap_extra_arity_..`,
  restated as `(\p. I (\a. ..)) x` against `\y. y + 1` (after curry the branches still differ in closure arity, and a
  same-arity twin proves, so the decline is the branch comparison). In `proof/tests/universal.rs`:
  `a_capturing_partial_application_created_inside_a_self_call_argument_gets_a_universal_proof`. In
  `benches/proofs.rs`: the two `partial_application_*` benches prove the same curried forms.
- **Acceptance tests, assertions unchanged.** `jit/tests.rs`'s two `partial_application_of_a_..self_recursive_root_..`
  tests (result, compiled, kernel-verified); they fail without the expansion.
- **Deleted.** `proof/tests/modules.rs#a_partial_application_callee_is_not_covered` (the row is `Accepted`;
  `verdicts_match` pins it); `jit/ir.rs`'s wrapper tests (`a_partial_application_must_match_its_wrapper`,
  `a_partial_application_wrapper_needs_a_lambda_root`, `a_partial_application_carries_its_roots_environment`,
  `a_closure_points_at_a_lambda`) and the Pap lines of `a_known_call_must_saturate_..`; `testing/ir_fuzz.rs`'s
  `MakePap` fixture and generator branch; the `MakePap` line of `a_dangling_reference_decompiles_to_nothing`; the "a
  partial application" case of `proof/tests/gate.rs#what_cps_cannot_take_is_not_covered`.
- **Regenerated and renamed.** `BASELINE` and `VERDICTS` rows of the two PAP rows and two new lines in the census
  gate-work golden. In `tests/golden_wat.rs` the raw loop records `REJECTED` for the five PAP corpus terms and asserts
  that exactly those five are declined; `partial_application_loop` and `a_pap_capturing` keep their specialised
  goldens, and `a_pap_non_capturing`, `over_application_pap_producing_root` and
  `tail_recursive_loop_with_pap_producing_root_self_call_arg` join the specialised list with new goldens.
  `proof/tests/gate.rs#a_closure_call_beside_a_pap_slot_is_not_covered` becomes `..beside_a_text_slot..` and its
  injected slot's label stops naming a wrapper, still pinning the gate's refusal of an unread `Item::Text` slot (the
  deleted "a partial application" case above passes vacuously once `try_compile` declines it).
- **Corpus-wide.** `verify/decompile/tests.rs`'s two corpus tests build each term through `compile_specialised`; the
  `MakePap` mutation kind and its helpers go, and the `applied >= 200` floor becomes `applied >= 190`, under the 194 mutants that remain (decision f1 of 2026-11-19).
- **Fuzz.** `compiled_and_interpreted_agree_on_random_terms` proves a generated sub-term with
  `prove_tail_recursive_universal` directly, and its generator emits raw PAPs (one failure off by flag). The test
  proves `compile_specialised`'s term for it instead (the raw term when nothing was specialised), the term the JIT
  would prove; the generator is unchanged (Prototype). The block fuzz's `compiled_count > SEEDS / 2` becomes
  `== SEEDS`, so a lost install fails the suite, and its "should mostly compile" message follows.
- **New.** C0, in `proof/tests/closures.rs`: `prove_closure_expr` proves the D4 term, two variants (a computed
  argument, a capture) and an over-application whose closure result is used as a value
  (`(\f. f 5) ((\a b. I (\c d. a+b+c+d)) n 1 2)`), each run against `eval` (before the fix the first panics in debug
  builds); in `jit/tests.rs`, the three trapping shapes (a `Rec` closure value over-applied by fewer arguments than
  its arrows) through `JitEngine::apply` agree with `eval` at n = 1000 (interpreted at
  C0, installed curried from C4), and at C5 the uncurried D4 sources compile and agree with `eval`. C1: `Eta` accepted
  on the exact shape, rejected on each condition in D2, and prompt on an R that is a 40-deep shared doubling chain
  (it hangs without the memo). C2:
  `curry_keeps_a_base_identity_redex_whose_argument_is_not_a_lambda`, calling `curry` directly (the pipeline compiles
  its terms through the arm until C5). C3: the minimal D0b case proved, re-checked by the kernel and run against eval,
  its ill-typed twin `g x 1` declining, and a `rec` whose nested lambda calls the self-reference at two arities not
  flagged by it, and a 40-deep shared doubling chain inside a nested lambda scanned promptly. C4: a curry test per expansion shape (a value argument, a computed argument, a capture, nested
  expansions, a closed inner expansion, and k = 0: a bare `Rec` value of two and of three binders, one as a lambda's
  body, one as another expansion's R and one as a base `I R` (it certifies), the same `Rec` at k = 0 and k = 1 in one term, and an entry `Rec` and a
  spine head left alone), each replayed by `spec_check`; `jit/tests.rs#a_rec_value_called_at_two_arities_is_interpreted`
  moves to installed and is renamed `..._installs_curried`;
  `curry_keeps_a_base_identity_redex_over_a_rec_partial_application`;
  `curry_declines_a_base_that_holds_an_expansions_eta_redex` (beside a control that curries);
  and a mutation test over every curry trace of the census
  and the curry tests (drop, swap, retarget an `Eta`), which `check` must reject unless the mutant is a reordering of
  the same steps. C5, in `proof/tests/closures.rs`: the prover declines a raw root ending in a `Rec` PAP, on the
  seven shapes D3 names, and proves the saturated one.

### Commits

The spec, not the spike's diff, is the source for the commits: the spike carries state-file toggles (`s3flag`) and
probe tests that no commit takes, and it measured states, not commits. So each commit runs its targeted tests and
every guard in `scripts/check/`, and each fixes the code docs, `TOUR.md` lines, `docs/types.md` sections and
`PARKED.md` entries its change makes false or creates (listed in Docs). The spec goes `active` at C0 and `done` at
C6.

0. **C0 Over-application typing** (D4: the typing and the tail) and its tests. Measured: lib passes, no census row
   moves (Prototype).
1. **C1 Eta step** (D2) and its tests; nothing emits it.
2. **C2 Curry's replay check** (D0a, the βv half: `strip`, then the comparison with `base`) and its test.
3. **C3 Scan through captures** (D0b) and its tests.
4. **C4 Expansion** (D1, extending C2's replay with the eta loop) and its tests, with a `well_typed` test on a `Rec`
   PAP base, a bare-`Rec` base and their curried forms. While the arm stands, `try_compile` accepts these terms first, so the census does
   not move.
5. **C5 The cut** (D3 and Tests). `scripts/check/size_allowlist.txt` lowers `compile_fuzz.rs`'s max to its new
   length. Beside the suite and `cargo bench -p tatic --no-run`, a one-off
   `rg -n -i "MakePap|Combinator::Pap|PartialApp|register_partial_app|pap_index|pap_ref|mk_pap|pap_env|pap_pos|PendingCombinator|emit_pap_wrapper|LitLambdaPartial|partial.application wrapper|PAP-root|pap slot|pap wrapper" crates/ scripts/check/`
   finds nothing once the comments and the `raw_check_check.sh` fixtures naming deleted symbols are reworded (no
   guard reads comment vocabulary, and the deleted types cannot be named in code).
6. **C6 Docs** (the long-form docs below).

## Docs

- Code docs and `TOUR.md`: the `verify/spec_check.rs` header ("Why βv and nothing more") and an `Eta` line in the
  tour (C1); every "checked βv traces" claim (`jit/compile.rs`'s `compile_specialised` and `compile_candidate` docs,
  the `jit.rs` header, the tour's Beta-v and trace lines) and the `jit.rs` note at the HM gate, which links the typing
  argument (C4); the tour's wrapper lines and `Combinator` glossary cites, and the doc comments on `build`'s sources
  and the gate's no-source arm (C5).
- `docs/types.md`: §4.6's `return_type_of` row for an over-application (C0); §3.1's description of the closure-call
  scan (it follows captures; the "capture of a capture" argument now rests on the walk denoting no nested body) and
  its later references, and the test comments that say the scan stops at a lambda (`proof/tests/universal.rs`,
  `jit/compile/tests.rs`, `jit/tests.rs`) (C3); the typing argument for curry's output, which the HM gate needs in the direction
  "typable whenever the base is": each `I` takes its lambda's type, and an expansion eta-expands one occurrence of R,
  applied or bare (it replaces R, never copies it), so R is still typed once (C4); §4.5's `LitLambda-Under` rule and its PAP prose,
  §4.6's row for an under-applied literal lambda (now undetermined) and the other wrapper mentions (C5).
- `PARKED.md`: new at C2, extended at C4, "Curry declines a base its replay cannot reach" (a base `I (\..)`; at C4
  also a base holding an expansion's eta redex), trigger: a term that loses an install to it; fix: a marker absent from the base (`\z. (\w. z) n` with a
  literal n the base lacks, two `BetaV` steps per insertion, at the cost of an extra combinator in every curried
  module). At C4, "A multi-arity `rec` closure value", whose trigger was an eta step, is deleted: D1's k = 0
  expansion compiles it. At C6, "A once-used syntactic PAP of a literal `rec` as a value" becomes a short
  `decided against` (x1 of 2026-11-18), and "The minimal curry rewrite set" drops partial applications from its wording.
- C6: `docs/proven.md`, `docs/benchmarks.md` and `README.md` (their wrapper mentions);
  `docs/tier-cycle/15-the-jit-and-the-target-machine/34-closures-through-the-gate.md` and
  `docs/superpowers/plans/2026-11-13-closures-through-the-gate.md` (the renamed gate test, the plan's cites marked as
  history); `docs/related-work/35-translation-validation-every-compilation-is-decompiled.md` (its `MakePap` mention);
  `docs/tier-cycle/15-the-jit-and-the-target-machine/36-what-blocks-the-last-notcovered-rows.md` (the PAP rows'
  bullet and the mechanisms row become history); a new finding section in that directory that takes over the
  Prototype's measurements and the width-rule alternatives of 2026-11-19 (fuzz terms moved from flat to curried, of
  3331: every module unary 739, WAT 1.71x; one width per module 594, 1.67x; width classes over flow 97), with its index line in `docs/tier-cycle/README.md` and the spike's valid run rows carried
  into `docs/runs.md`; `ROADMAP.md`, an s3 paragraph after s2's.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| replay check (D0a) | `jit/specialise.rs#curry` | the "base applies `I`" guard | the guard |
| scan through captures (D0b) | `jit/shape.rs` | a scan that stopped at lambda values | nothing |
| `Rec` expansion (D1) | `jit/specialise.rs#curry` | the PAP arm and wrapper | the compiler items in D3 |
| `Step::Eta` (D2) | `verify/spec_check.rs` | nothing (a new step kind) | nothing |
| over-application typing (D4) | `proof/closures.rs#return_type_of`, `proof/denote.rs#denote_closure` | "always `Int`" | nothing |
| prover declines on `Less` (D3) | `proof/closures.rs`, `proof/denote.rs` | `pap_ref` | the prover items in D3 |
| the one-variant enums (D3) | `jit/ir.rs`, `jit/compile.rs` | `Combinator`, `PendingCombinator` | both |
