### Unary closure calls nested (2026-11-14)

The question: if every closure value in a module takes one argument, can a k-argument closure call be built as k
one-argument calls, so the module stays `Dispatch::Fast` and the gate reads it with no mixed-arity guard, and what does
that move? Decision m6′ (the deep survey's synthesis), with the cap of decision t1. Code: `ir::Module::unary`, `compile.rs#nest_calls`; gate: `proof/gate.rs#nested`, `call_arities`, `apply` (and `call_sites`, deleted with the cost in e1); `nested` and `call_arities` were replaced on 2026-12-03 by `proof/gate/widths.rs#closures`, which reads the nesting from the terms.

- **Verdicts.** Four rows of `proof/tests/baseline.rs#VERDICTS` go from `NotCovered` to `Accepted`, and no other row
  moves: `inconsistent_arity_loop_carried_parameter_loop`, `inconsistent_arity_parameter`,
  `inconsistent_arity_under_applying_instance` and `inconsistent_arity_iterate`. Now 31 of the 40 rows are `Accepted`
  (27 before), 9 `NotCovered` (13), none `Rejected`. All four were census rows with scratch locals and no heap (the
  curried stages wrote them; "What blocks the NotCovered rows: a census"), so the 9 left are `open_redex_probe`, the
  over-budget `oversized_source_with_a_shrinking_step` and 7 scratch-local rows, all 6 heap rows among them. Curried
  census fragments drop from 6 to 2 (`a_curried_closure_call_is_not_covered` prints "curried census fragments: 2, of
  which call a closure: 2"). Run `2026-11-14-m6p-workspace`: the workspace suite, no failures.
- **Why it is sound for the gate.** Decompile folds a nested call back into one application, so translation validation
  sees the same hash; the source reading folds the same way (`apply` with `nest`), and the pairing counts the module's
  calls at arity 1. The nested reading of `f 1 2` over a one-argument `f` assumes `f 1` returns a closure; an ill-typed
  term breaks that, and the gate alone accepts `(\f. f 1 2) (\a. a + 1)`
  (`an_ill_typed_unary_site_is_accepted_by_the_gate_and_declined_by_the_jit`), so soundness rests on `well_typed`
  running first, which `prove_install` enforces by taking its `WellTyped` (decision w1; `PARKED.md`, "Closures of more than one arity in one module").
- **The cost model.** The `Fast` lowering evaluates a non-`Read` callee twice, so a nested k-argument call makes
  `2^k - 1` `call_indirect`s; `call_sites` weighed it so, until the work cap replaced the cost (e1) (`a_nested_closure_call_costs_its_doubling`). That puts the
  one live k=3 site tried, C4 (six one-argument closures, 7 calls), over `MAX_GATE_TREE`: 7 x width 6 x `CALL_WEIGHT`
  228 = 9576 against 8192 (9840 with its tree, v2's table below; x1's width product, which made it 289596, was deleted in z1), so it is `NotCovered` though it compiles (`unary_live_sites_install_with_a_proof`; the spike
  had costed the site as 1). C1, C8u, C7L and C6 install with a proof and agree with `apply_term`.
- **The budget is not too strict for C4; it under-weighted nested sites.** With the budget bypassed (probe
  `docs/runs/2026-11-14/patches/v2-c4-gate-work.patch`, test `v2_probe`, run `2026-11-14-v2-c4-gate-work-b`, release,
  pinned to `CFF`, machine at 69% CPU so the times are contended), the gate's kernel work (check / build) and wall time
  per row, against `doubling(12)`, the budget's anchor:

| row | cost | check work | build work | work / anchor | wall / anchor |
|---|---|---|---|---|---|
| `doubling(12)` | 8192 | 1347272 | 1074844 | 1 | 1 (2.78 s contended) |
| C1 (k=2) | 2300 | 111377 | 189635 | 0.12 | 0.13 |
| C8u (over-applied, k=3) | 4365 | 140243 | 392717 | 0.22 | 0.09 |
| K3w14 (k=3, every closure body an `if`) | 8276 | 3546673 | 21130035 | 10.2 | 2.2 |
| C4 (k=3) | 9840 | 10625328 | 76262648 | 35.9 | 5.7 |

  All four nested rows are `Accepted` once built, so C4's `NotCovered` is the budget alone, and rightly: it costs about
  six times the anchor's wall time. But the cost model grew far slower than the work: K3w14 was 1.01 times the budget
  and 2.2 times the anchor's wall, so a nested site just under the budget could take about twice the anchor's gate
  time (fixed by decision x1, next bullet). `C4x2` (two k=3 sites in one body) is outside the source reading
  ("position 0 is outside what the source reading takes"), so it was not measured.
- **A nested site's gate work is the product of its calls' widths (decision x1; the charge was deleted in z1, last bullet of the next).** Probe
  `docs/runs/2026-11-14/patches/x1-nested-site-rows.patch` builds one-site rows (k = 2 or 3; widths 2 to 9; bodies
  plain or under `if`s) and runs the gate with the budget bypassed; their retired instructions (best of 3, CPU 4,
  repeating within 0.1%; `docs/runs/2026-11-14/x1-icount.txt`) less a compile-only row (30 M), in nodes at
  `doubling(12)`'s 0.508 M instructions per node (`doubling(9)` and `(6)` scale 8.0 and 8.1 times per three levels, so
  linear):

| row | k | width | gate work (nodes) | cost before | cost now |
|---|---|---|---|---|---|
| `x1_k2b2` | 2 | 3 | 736 | 2300 | 2300 |
| `x1_k2b8` | 2 | 9 | 2838 | 6452 | 7136 |
| `x1_v11` | 3 | 3 | 3199 | 5056 | 7108 |
| `x1_v12` | 3 | 4 | 14814 | 6684 | 22872 |
| `x1_v21` | 3 | 5 | 63150 | 8282 | 86258 |
| `x1_k3b2` | 3 | 7 | 738527 | 11440 | 834976 |

  At k = 2 the work is quadratic plus a fixed part, about `29 * width^2 + 470` nodes over the five widths (`x1_k2b2`
  to `x1_k2b8`, within 3%); at k = 3 it grows like `width^7` over four (`0.45 M * width^7` instructions within 10% from
  width 4 up; width 3 sits over it by a fixed part; the local exponent rises from 5.3 to 7.3, so past width 7 it may
  outgrow the charge). So `call_sites` added (until z1), to a nested call's `2^k - 1` calls, the product of their widths,
  `width^(2^k - 1)` nodes, counted in sites of `CALL_WEIGHT` and rounded down: no new constant, and 0 at k = 2 up to
  width 6 (`a_nested_closure_call_costs_the_product_of_its_widths`, deleted in z1). It charges every row above at or over its work,
  and nearly predicts v2's rows: K3w14 (width 5) 86252 against 10.2 times the anchor (83600 nodes), and C4 (width 6)
  289596 against 35.9 times (294000, so 1.5% under; v2 counted kernel work, not instructions, so these pairs are
  coarser). The k = 2 rows stay charged above their work (2.5 to 3.2 times over the five). No verdict moves: every
  `VERDICTS` row and every live site is as it was (run `2026-11-14-x1-proof-tests-b`); a nested k = 3 site is now
  covered up to width 3, and K3w14 is `NotCovered`. The product was fitted on k = 3 only; why k = 2 looked
  quadratic, and what an argument's nested call does, are answered in the next bullet.
- **Gate work multiplies across every dispatch in a body, and two caches make it linear (y1 to y3).** Probe
  `docs/runs/2026-11-14/patches/y-linear-gate-work.patch` counts the proof generator's steps
  (`machine/sim.rs`, `sim_step` and `cont_rel` visits) on one- and two-site rows, with the budget bypassed; the
  counts are in `docs/runs/2026-11-14/y-counts.txt`, sections A to D.
  - *The law.* `cont_rel` visits are exactly `1 + w + ... + w^C`, with C the number of `call_indirect`s the body runs
    in sequence and w the width: 40, 259, 820 at k = 2 (C = 3) for widths 3, 6, 9; 3280, 21845, 97656 at k = 3
    (C = 7) for widths 3 to 5; 55987 for both `f 3 (g 1 2)` and `f 1 3 + g 1 2` at width 6 (C = 6). Each of a
    dispatch's w arms ends in the same continuation, which holds the next dispatch, and the generator walks it once
    per arm. So k = 2 is cubic too: at widths up to 9 its `w^3` is small next to the site's fixed work (2561 steps
    at width 9 against 296033 for k = 3 at width 5), which is why x1's instruction counts read as quadratic.
  - *Arguments and separate sites multiply too.* `f (g 1 2) 3` has C = 9 (the head `f (g 1 2)` is evaluated twice,
    so g's three calls run twice): 425 s at width 6 and 6551 s at width 8 (wall, one run, machine shared), about
    `w^9` at the k = 3 rows' speed. `call_sites` charges it 12579 and 18067. Two k = 2 sites in sequence (`f 1 3 +
    g 1 2`, C = 6) are charged as two sites, 8477 at width 6, while a body with the same C (`f 3 (g 1 2)`) does 0.7
    times the build work of k = 3 at width 5 (16.9 M against 23.6 M kernel work, section C), several times the
    anchor; at width 5 the same charge would come to about 7100, under the budget (inference from the formula). x1's product is right only for one nested site alone in its body.
  - *Wide k = 3 (y3).* Steps follow `w^7` exactly up to width 9; wall time rises a little faster (7.3, then 7.85 per
    width step from 7 to 9) and depends on the closures' bodies too (width 9: 214 s with padding closures, 298 and
    513 s with wider trees). Every such row costs over 2 million, so none is near the budget.
  - *The cause is in two places.* A memo of `cont_rel` by (depth, continuation pair), per `Sim`, cuts the
    generator's steps to linear (k = 3 width 5: 296033 to 137) and build work 55-fold (23.6 M to 0.43 M), but leaves
    the kernel's check work unchanged to the unit (3091633): hash-consing already made the proof a DAG. The kernel
    re-checks the shared proof once per arm, because `Checker::check` on a lambda against a Pi enters the binder and
    checks the body directly; only `infer` is cached, and an application's arguments go through `check`. A profile
    with the generator memo (`y_k3_p4`, run `2026-11-14-y-prof`) spent 0.8% in tatic's frames and the rest in
    `infer`, `check` and instantiation. Adding a cache of `check` successes by (term, expected type, context id) to
    `InferCache` makes check work linear too.
  - *With both caches* every row is linear: k = 3 build work 0.29 M to 0.80 M and check work 0.17 M to 0.39 M from
    width 3 to 9 (`y_k3_p6`: about 1 s against 214 s); `f (g 1 2) 3` at width 8, 6551 s before, builds and checks in
    1.3 s. Every row stays `Accepted`; the `proof::` suite (137 passed, the 2 failures being the budget's own tests
    with the budget bypassed) and the kernel and wasm suites pass with both caches.
  - *Landed (decision z1, 2026-11-15).* Both caches are in the code: `machine/sim.rs`'s `conts` (keyed by
    `Cx::depth` and the continuation pair) and `InferCache`'s `checked` in `crates/tatic-kernel/src/check.rs` (keyed
    like `infer`'s memo, by both terms and the context windows each can depend on). x1's product term is deleted from
    `call_sites`. `gate_work_is_linear_in_sequenced_dispatches` builds `f (.. (f 1 3) ..) 3` at depths 1 to 3 over 8
    closures (3, 9, 21 dispatches in sequence) and holds build and check work under 1.1 times the growth in sites;
    with the check cache off it fails at once (check work 11.8 times from 3 to 9 dispatches, run at width 3 so the exponential row ends; run `2026-11-15-z1-red2`).
    `gate_work_by_shape` (ignored; run `2026-11-15-z1-shape-fit`, kernel work, deterministic) prints each shape the cost
    weighs beside `doubling(12)`'s 1.66 M (build plus check):

| Row | Cost | Work (M) | Work / anchor | Cost / budget |
|---|---|---|---|---|
| `self_calls_32` | 7494 | 0.80 | 0.48 | 0.91 |
| `self_calls_64` | 14982 | 4.37 | 2.63 | 1.83 |
| `self_calls_16_tail_1920` | 7590 | 5.87 | 3.53 | 0.93 |
| `self_calls_8_tail_3000` | 7878 | 4.30 | 2.59 | 0.96 |
| C4 (k = 3, width 6) | 9840 | 0.77 | 0.46 | 1.20 |
| depth 1, width 8 (3 dispatches) | 5750 | 0.68 | 0.41 | 0.70 |
| depth 2, width 8 (9) | 16698 | 1.18 | 0.71 | 2.04 |
| depth 3, width 8 (21) | 38590 | 2.26 | 1.36 | 4.71 |
| depth 1, width 16 | 11270 | 1.65 | 1.00 | 1.38 |
| depth 1, width 32 | 22310 | 4.87 | 2.93 | 2.72 |
| depth 1, width 64 | 44390 | 16.35 | 9.85 | 5.42 |

  - *What the refit found.* Work is linear in the dispatches in sequence (an added dispatch over 8 closures costs
    about 90 k, 55 nodes of the anchor per arm, against `CALL_WEIGHT`'s 228) but not in width: one dispatch's work per
    doubling of width rises 1.9, 2.4, 2.9, 3.4 times from width 4 to 64, so a dispatch over w closures costs about
    `w^2` at large w, and the self-call family grows faster than linear in its sites too (3.8 and 5.4 times per
    doubling past 16). No single per-site weight fits both. The cost errs both ways: dispatch rows are charged
    over their work (C4 at 0.46 of the anchor and depth 2 at 0.71 are refused), while the two self-call rows with a
    straight-line tail, from the v0.8 review probe, are admitted at 0.93 and 0.96 of the budget with 3.5 and 2.6
    times the anchor's work (their wall time, about 3 s, is in the `PARKED.md` entry below). The check cache does not
    fix them: their check work is 2.7 M and 2.0 M with it. `CALL_WEIGHT` stayed 228 until the
    cost was replaced by the work cap ("The work cap replaces the cost", below; decision e1).
  - *A work cap in place of the cost: spike (decision b1, 2026-11-15).* A limit on `tatic_kernel::work()` that unwinds
    out of the kernel (`resume_unwind`, caught at the gate) and refuses `NotCovered`, set at `doubling(12)`'s 1,660,612
    with the cost check off: 257 of the 259 proof and JIT tests pass, the mutant tests among them, so no `Rejected`
    became `NotCovered`; the two that fail are the intended moves (C4 is `Accepted`; the `CALL_WEIGHT` test's k=35
    self-call term is no longer refused; run `2026-11-15-b1-spike-cap2`). Time per unit of work, best of 3 untimed
    (run `2026-11-15-b1-spike-tpw3`): 130 to 250 ns at or under the cap (the anchor 132 ns, 218 ms), rising to 350 ns
    at 59 M work as the terms outgrow the caches. The slowest admitted row found is 16 self-calls with a 400-term tail,
    1.39 M work in 344 ms, so the cap bounds gate time to about twice the anchor's, where the weight admitted 9 times
    (the 1920-term tail, 1.9 s in that run). Build time per unit of work stays in the same band, so the generator's
    uncounted work (`cont_rel`, `sim_step`) does not escape the count on these shapes.
  - *Why a dispatch costs `w^2` (2026-11-15).* Neither the arity nor the extra arguments: the same call with the pads
    as numbers holds its work flat (175 k to 195 k from 5 to 61 pads), while closures as pads grow it about 3.4 times
    per doubling (run `2026-11-15-c1-int-pads4`). The proof's `whnf` steps grow fastest (107 k to 4.4 M from width 8
    to 64). Counted per arm (decision f3, a throwaway count with `sim_step` instrumented, kept nowhere): the machine
    side of arm j's step costs about 8000 + 2050 j work, almost all `whnf_step`, and the source side a constant 15. The
    cost is in the arm's entry `calls (lit p) ...`: `machine/statement.rs#table` picks a callee by a chain of real
    `eq_bv` tests (own position first, then the callees in order), each a 64-bit comparison of about 2200 steps, so
    arm j reduces j of them and w arms about `w^2/2`. The `eq_bit` chains (`machine/statement.rs#call_dyn`, the
    machine's `dispatch_chain`) are walked without reduction, so a bit-trie there would not help (it was the f2
    proposal; its premise was wrong). Entering arm p's callee directly, as the source's `call_dyn` already does,
    drops the per-arm cost to a constant 21 and halves the dispatch rows (width 64: build 12.7 M to 5.88 M, check
    3.64 M to 2.80 M; c4: 519 k / 246 k to 302 k / 179 k; branch `spike-direct-arms` (7746f13, deleted), 259 of 259 proof and JIT tests
    pass, run `2026-11-15-f2-direct-arms-shape`). Width still grows about 3 times per doubling past 16; that rest is
    `shift` (build: 4.8 M of 5.9 M at width 64, check 1.8 M of 2.8 M), which this sub-bullet first put down to the source-side copying of the next; it is the module-wide pieces staying open (the m2 sub-bullet below).
  - *Why the tail rows cost calls times tail (2026-11-15).* Check work is about `m (168 + 85 k)` for k self-calls and
    an m-term tail (16 calls: 408 k to 2.71 M from m = 240 to 1920; 8 calls with 3000 terms: 2.05 M), against 168 per
    term with no calls (run `2026-11-15-c1-int-pads4`). The proof term grows the same way and the statement does
    not: 41 distinct proof nodes per tail term with one call, 266 with 16, while the statement stays near 10 per
    term at both (a throwaway count on branch `spike-work-cap` (da73b8b, deleted), untimed). So the generator emits the tail several times over, and the kernel
    checks what it is given. Traced (decision f1): `machine/sim.rs#cont_rel_walk` builds `\a mu. sim(k2 a mu, ks2 a)`,
    and `c.at(ks2m)` shifts the source continuation, which holds the rest of the source with the tail, by 2 before
    `whnf` instantiates it. The rest mentions variables bound outside, so under de Bruijn every call rebuilds it:
    `ks2` grows about 20 nodes per tail term at each call, against 4 for the machine side `k2`, whose code list is
    closed and shared. That gives the tail rows' `k m`, and the self-call rows' growth near `k^2/2` (`shift` is 490 k
    of 520 k build work at k = 32). The generator alone cannot avoid it, since the proof must name the source
    remainder at each depth and the kernel has no `let`; lambda-lifting the continuation fixes it (the
    landing sub-bullet below, decision n1).
  - *The work cap replaces the cost (decisions e1, g1, h1, 2026-11-15).* Direct arms landed (h1): a `call_indirect`
    arm enters its callee directly (`machine/prog.rs#MeaningEnv`'s `direct`). Then `MAX_GATE_TREE`, `cost`,
    `call_sites`, `CALL_WEIGHT` and `module_cost` were deleted, with no tree pre-check; the gate runs build and check
    under `tatic_kernel::within_work(MAX_GATE_WORK, ..)` (`proof/gate.rs#MAX_GATE_WORK`, 2^21, the smallest power of
    two above the anchor's work), and a run that ticks past it unwinds with `OverWork` and is `NotCovered`. C4 is `Accepted`
    (`unary_live_sites_install_with_a_proof`); `doubling(13)` and the 1920-term tail row are `NotCovered` by work,
    and a gate run after a stopped one counts the same work (`a_term_over_the_budget_is_not_covered`). The kernel's
    tests stop a call at exactly its budget, inside nested budgets and inside a stack segment
    (`crates/tatic-kernel/src/tests/budget.rs`). Unwinding is safe because every kernel state a stop can leave half
    built is reset on the next entry (`scoped` closes the region, `with_infer_cache` takes the cache out, `def_eq_in`
    clears `EQUAL`); `scripts/check/catch_unwind_check.sh` keeps `panic = "abort"` out of every profile. Accepted
    cost: the cap reads the machine side's work too, so padded code can turn a `Rejected` into `NotCovered`, which
    `kernel_verify` then decides (`PARKED.md`, "A source-only gate budget").
  - *What a stop costs to unwind (decision j3, 2026-11-15).* `def_eq` on two `n`-deep chains, run whole against the same
    call stopped one unit before its end, at its deepest point (`time_a_stop_through_stack_segments` in
    `crates/tatic-kernel/src/tests/budget.rs`, best of 5, timed lease, run `2026-11-15-j3-unwind-segments-d`). The stop
    adds about 0.1 µs per level it unwinds (0.07 to 0.19 µs on 9 of the 10 rows, from 25 k to 400 k levels; one row,
    100 k levels on the 1 MB thread, added 0.5 ms), and stack segments add nothing visible: at 400 k levels it adds
    39 ms with 388 segment entries on a 1 MB thread and 45 ms with none on a `CHECK_STACK` thread (full runs 135 ms and
    104 ms). Against the call's own time it is 0.3 to 1.8 times, highest on the `CHECK_STACK` thread, where the call is
    fastest. A stopped gate run unwinds at most one level per tick, so its stop costs at most about 0.1 µs per unit of
    work, under the 130 to 250 ns each unit cost to do (inference from the per-level cost; a gate run's depth was not
    measured).
  - *What `table` costs static calls in real modules (decision j2, 2026-11-15).* Kernel work, build and check, for the
    31 `Accepted` census rows with `machine/statement.rs#table` comparing all 64 bits and, on branch `spike-j2-table`,
    only the low 8 (runs `2026-11-15-j2-census-work-full2` and `-low8`; rows in `docs/runs/2026-11-15/j2-table-chain.tsv`).
    Scaled by 64/56, the chain costs a median 2.1% of a row's work and at most 16.5% (`fib`). Every row with a static
    call reduces exactly one test, about 5200 work: the first test of the chain, a self call's own position. The other
    rows reduce none and differ by 0.2 k to 0.7 k (the smaller term). A bit-trie (h2) would not help: the one test a row
    pays is the chain's first, and a trie over 64 bits makes the same 64 bit tests. Only comparing fewer bits would save
    it (`PARKED.md`, "Comparing fewer bits in `table`").
  - *Lambda-lifting the source continuations: spike (decision i1, 2026-11-15).* On branch `spike-i1-lift`, `Cx` records
    each binder's type and `SEnv::call` and `call_dyn` (`machine/statement.rs`, the only places the source reifies a
    continuation) pass theirs through `Cx::lift`: `K x_{L-1} .. x_0` with `K` closed, over the fewest innermost binders
    that close the continuation and the types of those binders. A shift then copies the `L` variables, not the
    remainder. Every test passes (the proof, JIT and wasm suites, run `2026-11-15-i1-suite-lift`) and every row stays
    `Accepted`. Kernel work, build plus check (runs `2026-11-15-i1-shape-base` and `-lift`, deterministic):

| Row | Before (M) | Lifted (M) | Ratio |
|---|---|---|---|
| `doubling(12)` | 1.66 | 1.66 | 1.00 |
| `self_calls_16` | 0.21 | 0.16 | 0.77 |
| `self_calls_32` | 0.80 | 0.34 | 0.42 |
| `self_calls_64` | 4.37 | 0.82 | 0.19 |
| `self_calls_16_tail_1920` | 5.87 | 2.36 | 0.40 |
| `self_calls_8_tail_3000` | 4.30 | 2.52 | 0.59 |
| C4 | 0.48 | 0.63 | 1.30 |
| depth 3, width 8 | 1.29 | 1.62 | 1.26 |
| depth 1, width 64 | 8.68 | 10.52 | 1.21 |

  - *What the spike shows.* Lifting removes most of the self-call rows' `k^2`: per doubling of the calls, work grows
    2.0 and 2.4 times from 16 to 64 (3.8 and 5.4 before), and the tail rows lose 41% to 60%. Build work falls on every
    row with a call (`self_calls_64` 3.02 M to 0.42 M); check work rises on the dispatch rows and on small ones
    (`self_calls_2` 11 k to 31 k, C4 179 k to 334 k, width 64 2.80 M to 4.65 M); the next sub-bullet finds why.
  - *Where the lift's check work goes, and a narrower lift (decision k3, 2026-11-15).* On branch `spike-k3m2-sites` (deleted;
    3c8a1dc) the kernel charges each tick to its caller's `file:line`, per site kind, with the costliest call's term
    kept (runs `2026-11-15-k3m2-arm-none`, `-arm-i1` and `-arm-used`, deterministic counts). At width 64 the i1 lift's
    extra check work is in two places: `infer`'s application rule instantiating a spine's domains with the pending
    arguments (`check.rs:539`, 0.66 M to 1.65 M) and the context lookup shifting a binder's type out to the use
    (`check.rs:310`, 0.22 M to 0.92 M). `infer` itself does not move (0.27 M both), so the guess above that the kernel
    re-infers each `K`'s binder types was wrong: `K`'s telescope closes over nearly every binder, those binders' types
    are large (about 75 k nodes) and dependent, and each use copies them. Lifting over only the variables the
    continuation uses (`Cx::lift_used` on the branch: `K u_1 .. u_m`, each binder's type pointing outward except for
    the earlier used variables) keeps i1's gains and loses nothing on the dispatch rows (work in k, build plus check):

| Row | Before | i1 lift | Used-variables lift |
|---|---|---|---|
| `doubling(12)` | 1660 | 1660 | 1660 |
| `self_calls_2` | 31 | 51 | 50 |
| `self_calls_64` | 4374 | 819 | 850 |
| `self_calls_16_tail_1920` | 5868 | 2363 | 2417 |
| `self_calls_8_tail_3000` | 4302 | 2524 | 2605 |
| C4 | 481 | 627 | 469 |
| depth 3, width 8 | 1286 | 1616 | 1162 |
| depth 1, width 64 | 8678 | 10519 | 8675 |

    Every row stays `ok`; the proof, JIT and wasm suites pass with it (run `2026-11-15-k3-suite-used`). The census rows
    were not rerun.
  - *Which shifts make the dispatch rows' width term (decision m2, 2026-11-15).* Same counters, width 64 (build
    5.88 M, of it 4.82 M `shift`). Three generator-side places, each growing 3.3 to 3.6 times per doubling of the width:
    the machine-side `whnf` in `machine/sim.rs#sim_step` (2.84 M over 844 calls, mostly beta instantiation of bodies up
    to about 104 k nodes with 22 loose variables, 1.27 M of it shifting arguments); `Cx::at` moving the module-wide
    terms into place (about 2.0 M: `machine/prog.rs` lines 465 and 507, `machine/statement.rs#table` and `#law`, three
    sites in `machine/sim.rs`), each 58 k to 104 k nodes with 4 to 8 loose variables, copied once per depth; and the
    rule scan in `machine/sim.rs#sim_step`, which compared every rule's `bm` by `def_eq` before decision o1, below (0.98 M over 6241 calls, `w`
    per call step; `kind()`, which names what each side is doing for the reasons, ran twice per step comparing heads). The check side copies the same terms (`check.rs:544` 0.89 M,
    `check.rs:539` 0.66 M). So the width term is not the source continuation but the module-wide pieces staying open.
    Lifting those pieces too (`SEnv::real`'s `bm`, `bs`, `hc`, `sc` over the variables they use, when over 256 nodes;
    runs `2026-11-15-k3m2-arm-real` and `2026-11-15-k3m2-real-{ms,hc,m,s}`) cuts width 64 from 8.68 M to 2.70 M and
    C4 from 0.47 M to 0.23 M, but lifting `bs` raises `doubling(12)` from 1.66 M to 2.06 M, over the 2^21 cap: the
    lifted `bs` becomes a closed prefix that `closed_prefix_spine` (`reduce.rs:99`) instantiates once per argument list
    (24.6 k calls, 0.28 M). Lifting `bm` alone keeps the anchor at 1.72 M with the same width gain:

| Row | Used-variables lift | Plus `bm` | Plus `bm`, `bs` |
|---|---|---|---|
| `doubling(12)` | 1660 | 1719 | 2120 |
| `self_calls_64` | 850 | 853 | 854 |
| C4 | 469 | 229 | 226 |
| depth 3, width 8 | 1162 | 533 | 520 |
| depth 1, width 16 | 968 | 384 | 383 |
| depth 1, width 32 | 2678 | 930 | 927 |
| depth 1, width 64 | 8675 | 2704 | 2700 |

    Lifting every mark over 256 nodes instead ran out of memory (run `2026-11-15-k3m2-arm-marks`, 12 GB cap).
  - *The lift landed (decision n1, 2026-11-15).* `Cx` records every binder's type (`under` takes it), and `Cx::lift`
    lifts a term over the variables it uses. `SEnv::call` and `call_dyn` lift their continuation and `SEnv::real`
    lifts `bm`, not `bs` (above). A threshold of 256 nodes below which nothing is lifted changed no row by more than
    1 k and was dropped (runs `2026-11-15-n1-census_gate_work-th256` and `-gate_work_by_shape-th256`). Work in k,
    build plus check, before and after (runs `2026-11-15-n1-gate_work_by_shape-base` and `-n1`, and for the 31
    `Accepted` census rows `2026-11-15-n1-census-base` and `-n1`, deterministic counts; every row stays `Accepted`):

| Rows | Before | After | Ratio |
|---|---|---|---|
| `doubling(12)` | 1661 | 1719 | 1.04 |
| `self_calls_2` | 31 | 52 | 1.66 |
| `self_calls_64` | 4375 | 854 | 0.20 |
| `self_calls_16_tail_1920` | 5868 | 2446 | 0.42 |
| C4 | 481 | 230 | 0.48 |
| depth 1, width 64 | 8679 | 2705 | 0.31 |
| census, all 31 rows | 1598 | 1465 | 0.92 |
| census, largest row | 155 | 104 | 0.67 |
| census, `fib` | 31 | 61 | 1.94 |
| census, `held_out_a` | 34 | 72 | 2.08 |

    Small rows with a call pay a constant: `fib`, `factorial`, `held_out_a` and `self_calls_2` gain 20 k to 38 k each,
    about 2% of the cap (attributed in decision q4 and removed in decision r1, both below). The closure-carrying
    census rows fall 22% to 44%.
  - *The rule scan compares by identity first (decision o1, 2026-11-15).* The machine's `Bm` at a call is the rule's
    own term as built, so `machine/sim.rs#sim_step` now finds the called rule by `==`, at first falling back to
    `def_eq` when no rule matched that way. Across all 12 test binaries of the wasm, proof and kernel crates with ignored tests
    (run `2026-11-15-o1-probe-2`, a temporary panic on the fallback, `--no-fail-fast`; the first probe,
    `2026-11-15-o1-fallback-probe`, stopped after one binary) the fallback was never taken, and in two calls the
    identical rule was not the first `def_eq` one (both are sound picks). The work falls on the dispatch rows (runs
    `2026-11-15-o1-gate_work_by_shape` and `-census_gate_work` against the n1 runs, deterministic counts, work in k,
    build plus check): width 64 2705 to 1730 (build 2134 to 1154), width 32 930 to 665, depth 3 width 8 533 to 408, C4
    230 to 177; `doubling(12)`, the self-call and tail rows do not move; the 22 shape lines (21 rows, width 8 counted twice) total 15443 to 13819 and
    the census 1465 to 1462, every row still `ok` or `Accepted`. Check work rises 1% to 2.4% on the same rows (width 64
    571 to 576): the skipped `def_eq` calls had warmed state the check reuses, since the probe arm, which still runs the
    scan but uses the identical pick, checks in exactly n1's 571080. The fallback was then deleted (decision p1): a call
    whose `Bm` is not a rule's own term is not covered and runs on the unproved path. In the same change `sim_step`
    names what each side is doing (`kind`) only when it reports a reason, not on every step; build work falls again,
    most on `doubling(12)` (1719 to 1662, build 1075 to 1018), the 22 shape lines 13819 to 13618 and the census 1462 to
    1460, with check work unchanged (runs `2026-11-15-p1q1-gate_work_by_shape` and `-census_gate_work`).
  - *Where the small rows' constant goes (decision q4, 2026-11-15).* With the k3 counters ported onto main (branch
    `worktree-wf_79bbff3f-350-1`, de3d6b5, deleted after r1; an arm that turns `Cx::lift` off; runs `2026-11-15-q4-all-lift`,
    `-all-nolift`, `-div-*`, `-t-*`), build work does not move (`fib` 20.0 k to 20.1 k) and the constant is all check:
    `fib` 11.4 k to 41.0 k, `self_calls_2` 11.4 k to 32.1 k, `factorial` 31.1 k to 51.9 k, `held_out_a` 12.1 k to
    49.1 k. Of `fib`'s, 29.7 k is one call: `check_node`'s final comparison of inferred against expected type, mostly
    instantiation in `closed_prefix_spine` (`reduce.rs:99`, 2 to 2437 calls). The cause is the probe: the proof is
    built under a variable `CH` standing for `choose` and closed by applying it to `choose_fn()`, while the statement
    is built with `choose` inline. `Cx::lift` makes `CH` a parameter of the proof's `K` but leaves `choose` inside the
    statement's, so after substitution the two sides hold different closed lambdas that agree only after beta;
    unlifted, the comparison was cheap (831 work over 1734 calls). The calls' continuations carry about 28 k of it and
    `bm` about 1.3 k; lifting one side only does not help; a size threshold cannot separate small rows (their lifted
    terms span the big rows' sizes; inferred from the logged sizes, no threshold run). A prototype builds the statement
    under the same probe and then puts `choose_fn()` in, and takes the proof's own `bm` and `bs` from the same lifted
    pieces: work in k, build plus check, `fib` 61.1 to 21.7 (31.4 unlifted), `factorial` 67.8 to 40.7,
    `doubling(12)` 1662 to 1584, `self_calls_64` 852 to 548, C4 175 to 128, width 64 1723 to 890, and the census
    (30 rows) 1392 to 856, every row still checking (runs `2026-11-15-q4-all-probe-own`, `-census-probeown`,
    `-tests-tatic-probe`, `-tests-wasm-probe`). The per-site rows are inclusive and overlap; the by-kind totals add up.
  - *The statement is built under the probe too (decision r1, 2026-11-15).* `machine/statement.rs#through_probe` builds
    the statement under `CH` and then puts `choose_fn` in, and `machine/sim.rs#proof_open` takes the entry's own `bm`
    and `bs` from `Ctxt::real`, so both sides lift the same pieces; one build path remains (the `Option` probe and the
    inline `choose` are gone). `the_probe_built_statement_is_the_inline_one` checks that the statement is `def_eq` to
    the one built with `choose_fn` in place of the probe, and differs under a choice that ignores its condition; it and
    `census_gate_work` (all 31 `Accepted` rows) also check that the kernel's inferred type of the proof is the
    statement itself, by `==` (decision t2): built the old way it is not, and both fail (checked by putting the inline
    build back). Both work tests now also hold the counts (decisions u1, v1): `census_gate_work` and
    `gate_work_by_shape` are no longer ignored and compare their lines with the goldens
    `crates/tatic/tests/golden/gate_work_census.txt` and `gate_work_shape.txt` (`proof/tests/gate.rs#check_work_golden`),
    rerecorded with `UPDATE_GOLDEN=1`; the counts are the same in debug and release, and the two run in about 3 s in
    debug. A run of either now drops `--ignored`, which would skip them. The
    counts match the prototype's (runs `2026-11-15-r1-gate_work_by_shape` against `-p1qb-gate_work_by_shape`, and
    `-r1-census_gate_work` against `-p1q-census_gate_work`; work in k, build plus check): `fib` 61.1 to 21.7,
    `doubling(12)` 1662 to 1584, `self_calls_2` 52 to 22, `self_calls_64` 852 to 548, C4 175 to 128, width 64 1723 to
    890, the 22 shape lines 13618 to 10586 and the census (31 rows) 1460 to 897, every row still `ok` or `Accepted`
    (suites: run `2026-11-15-r1-suite`).
- **The cap.** Decision t1 capped the nesting at 3 arguments (`MAX_NEST`; a wider call kept its flat form and the gate did
  not read it nested) because the `Fast` lowering evaluated a non-`Read` callee twice, so a k-argument call made
  `2^k - 1` `call_indirect`s. Step 2 of v0.12 lowers the head once into a scratch slot (doc 38, "Step 2"), so a site is
  k `call_indirect`s, and the cap, `widest_call` and `nested`'s clause are deleted: every unary module nests, at any
  width (`a_generic_unary_module_nests_a_four_argument_call_and_stays_fast`, `a_unary_four_argument_closure_call_nests`).
- **The curried-dispatch bench changed meaning.** `samples::inconsistent_arity_loop_carried_parameter_loop` is unary, so
  its bench group now measures the nested form; curried dispatch has no bench until a non-unary sample replaces it.
