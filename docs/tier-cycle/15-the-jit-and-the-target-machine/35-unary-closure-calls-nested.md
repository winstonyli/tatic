### Unary closure calls nested (2026-11-14)

The question: if every closure value in a module takes one argument, can a k-argument closure call be built as k
one-argument calls, so the module stays `Dispatch::Fast` and the gate reads it with no mixed-arity guard, and what does
that move? Decision m6′ (the deep survey's synthesis), with the cap of decision t1. Code: `jit/ir.rs#MAX_NEST`,
`ir::Module::unary`, `compile.rs#nest_calls`; gate: `proof/gate.rs#nested`, `call_arities`, `apply`, `call_sites`.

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
  `2^k - 1` `call_indirect`s; `call_sites` now weighs it so (`a_nested_closure_call_costs_its_doubling`). That puts the
  one live k=3 site tried, C4 (six one-argument closures, 7 calls), over `MAX_GATE_TREE`: 7 x width 6 x `CALL_WEIGHT`
  228 = 9576 against 8192 (9840 with its tree, v2's table below; 289596 since decision x1 adds the width product), so it is `NotCovered` though it compiles (`unary_live_sites_install_with_a_proof`; the spike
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
- **A nested site's gate work is the product of its calls' widths (decision x1).** Probe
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
  outgrow the charge). So `call_sites` now adds, to a nested call's `2^k - 1` calls, the product of their widths,
  `width^(2^k - 1)` nodes, counted in sites of `CALL_WEIGHT` and rounded down: no new constant, and 0 at k = 2 up to
  width 6 (`a_nested_closure_call_costs_the_product_of_its_widths`). It charges every row above at or over its work,
  and nearly predicts v2's rows: K3w14 (width 5) 86252 against 10.2 times the anchor (83600 nodes), and C4 (width 6)
  289596 against 35.9 times (294000, so 1.5% under; v2 counted kernel work, not instructions, so these pairs are
  coarser). The k = 2 rows stay charged above their work (2.5 to 3.2 times over the five). No verdict moves: every
  `VERDICTS` row and every live site is as it was (run `2026-11-14-x1-proof-tests-b`); a nested k = 3 site is now
  covered up to width 3, and K3w14 is `NotCovered`. The product is the fitted law for k = 3 only: at k = 2 it would
  predict `width^3`, the data say less, and why is open. Also unmeasured: a nested call inside a nested call's
  argument adds its own product where the gate's walk may multiply them (every row has one site).
- **The cap.** `MAX_NEST` is 3: a unary module with a wider call keeps its flat calls and today's rule, and the gate does
  not read it nested (`a_closure_call_past_max_nest_stays_flat`, `a_unary_closure_call_past_max_nest_is_not_covered`,
  which checks `nested` directly because the budget refuses any nested k=4 reading first: 15 calls over at least 4
  closures). The cap and its replacement are parked (`PARKED.md`, "Nested closure calls double per argument").
- **The curried-dispatch bench changed meaning.** `samples::inconsistent_arity_loop_carried_parameter_loop` is unary, so
  its bench group now measures the nested form; curried dispatch has no bench until a non-unary sample replaces it.
