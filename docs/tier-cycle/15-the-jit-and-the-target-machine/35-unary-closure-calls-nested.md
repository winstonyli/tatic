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
  228 = 9576 against 8192, so it is `NotCovered` though it compiles (`unary_live_sites_install_with_a_proof`; the spike
  had costed the site as 1). C1, C8u, C7L and C6 install with a proof and agree with `apply_term`.
- **The budget is not too strict for C4; it under-weights nested sites.** With the budget bypassed (probe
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
  six times the anchor's wall time. But the cost model grows far slower than the work: K3w14 is 1.01 times the budget
  and 2.2 times the anchor's wall, so a nested site just under the budget can take about twice the anchor's gate time.
  Inference, not checked: every nested level calls into the same arity-1 dynamic set, so the walk branches over it at
  each level (about `width^k` paths) where `call_sites` charges `(2^k - 1) * width`. Recorded against the parked call
  budget (`PARKED.md`, "A call budget that bounds gate time"). `C4x2` (two k=3 sites in one body) is outside the source
  reading ("position 0 is outside what the source reading takes"), so it was not measured.
- **The cap.** `MAX_NEST` is 3: a unary module with a wider call keeps its flat calls and today's rule, and the gate does
  not read it nested (`a_closure_call_past_max_nest_stays_flat`, `a_unary_closure_call_past_max_nest_is_not_covered`,
  which checks `nested` directly because the budget refuses any nested k=4 reading first: 15 calls over at least 4
  closures). The cap and its replacement are parked (`PARKED.md`, "Nested closure calls double per argument").
- **The curried-dispatch bench changed meaning.** `samples::inconsistent_arity_loop_carried_parameter_loop` is unary, so
  its bench group now measures the nested form; curried dispatch has no bench until a non-unary sample replaces it.
