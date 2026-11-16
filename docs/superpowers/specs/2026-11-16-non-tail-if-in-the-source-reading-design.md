---
status: draft
---

# A non-tail `If` in the source reading

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. At v0.12.0, 34 of 40 census rows are `Accepted`, 6
`NotCovered` and none `Rejected` (`proof/tests/baseline.rs#VERDICTS`). One of the six,
`calls_a_capturing_closure_picked_by_if` (row A), is blocked only because `proof/gate.rs#parse` reads an `If` in tail
position alone (`docs/tier-cycle/`, "What blocks the last NotCovered rows"; `PARKED.md`, "A non-tail `If` in the source
reading (decision g1, 2026-11-15)"). This spec lets `parse` read an `If` in any position. Row A moves to `Accepted`, so
`VERDICTS` reads 35 / 5 / 0.

Decision g1 parked this on the belief that an `If` in argument position needs a join continuation, because the CPS
step copies the continuation into both arms. Correctness doesn't need one (only linear cost would): the machine copies the rest of its code into both arms the
same way (`machine/prog.rs`, `Ins::If` in `seq_step`), so the walk pairs them arm by arm.

## What is already there (surveyed 2026-11-16, at `01874f1`)

- `tatic-wasm/src/machine/source.rs#cps`, the machine, the lowering and the walk all take an `If` in any position.
  Only `parse` refuses one: its arm `Shape::If(c, t, e) if tail` falls through to `None` when `tail` is false, and
  every operand, argument and condition is read with `tail = false`.
- Of the 40 census rows, only row A and `inconsistent_arity_runtime_chosen_instance` (row B) have a non-tail `If`, in
  both the argument of a combinator call at the entry (runs `2026-11-16-s1-rows-probe` to `-probe3`; probe code not kept). Row B also
  needs the curried reading.

## The spike

Variant J0 drops the guard (plus a throwaway sweep test). Variant J also shares the continuation: `cps`'s `If` arm lifts
`k` once with `SEnv::kont`, and each arm ends in `kont v m`. Work is `tatic_kernel::work()`, build plus check (untimed
counts; runs `2026-11-16-s1-sweep-j0b` and `-sweep-j`). Patches: `docs/superpowers/spikes/2026-11-16-s1-non-tail-if-spike-j0.patch`
and `-j.patch`, both applying to `01874f1`.

| term | J0 total | fraction of the cap | J total |
|---|---|---|---|
| row A as the census gates it (specialised) | 62,398 | 0.030 | 61,462 |
| k `If`s summed as operands, k = 10 | 1,900,943 | 0.906 | 1,768,515 |
| the same, k = 11 | 3,791,719 | 1.81 (`NotCovered`, over the work budget) | 3,540,801 |
| k `If`s as call arguments, k = 10 | 1,778,650 | 0.848 | 1,819,511 |
| k `If`s nested in an arm, k = 10 | 43,268 | 0.021 | 42,218 |

- Nested `If`s stay linear, since an arm's rest is its parent's continuation.
- Under J0, `\a b. if (if a < b then a else b) < 1 then 1 else 0` (an `If` inside the condition's comparison) is
  `Accepted` (run `2026-11-16-s1-cond-probe`; probe code not kept, the new positive test pins it).
- The J0 suite fails exactly the four tests under Checks (run `2026-11-16-s1-j0-suite-nff`).

## Design

### D1. Delete the `tail` flag (J0)

`proof/gate.rs#parse` loses its `tail: bool` parameter: `sub` is deleted in favour of `parse`, and `all` and
`source_fn` stop passing `false` and `true`. (The spike dropped only the guard; the full deletion is first compiled by the builder.) The `If` arm becomes:

```rust
Shape::If(c, t, e) => {
    let Shape::Prim(p, a, b) = classify(store, c, arity, rd.self_idx) else { return None };
    Src::cond(rd.table, p.name(), sub(a)?, sub(b)?, sub(t)?, sub(e)?)
}
```

**Decide (D1, the continuation at a non-tail `If`):**
Searched: tried a join node, a walk memo and the flag moved into `cps`; removed all three with the flag, its guard and
its plumbing, since no census row pays for them.
- a1 **Copy it into both arms (J0)** (recommended): delete the flag and add nothing.
    - Pro: the fewest concepts, no existing golden line moves, and the machine copies the same way; Con: sequential
      `If`s cost about 2^k, so in the sweep's term shape 11 or more in one function are `NotCovered`.
- a2 **Share it (J)**: J0 plus `cps`'s `If` arm lifting `k` once with `SEnv::kont`.
    - Pro: 7% less work at k = 10 summed; Con: 2% more as arguments, the doubling stays because the walk unfolds
      `kont v m`, and both work goldens move (totals -0.1% to +2.4%, run `2026-11-16-s1-j-suite`).
- a3 **A real join**: J plus a shared continuation in the machine's `Ins::If` and a walk memo after the `If`.
    - Pro: linear in k; Con: changes the trusted machine program and the walk for a cost no row pays.

Under a1, the PARKED entry "A non-tail `If` in the source reading (decision g1, 2026-11-15)" is replaced by "A join
continuation at a non-tail `If`" (a3), with this spike as evidence. Its trigger: a census row or hot JIT term with
about 8 or more sequential non-tail `If`s in one function, or one that comes back `NotCovered` over the work budget.
The new entry drops the old one's mention of row B. The other g1 entry (`PARKED.md`, the curried dispatch, decision
g1 of 2026-11-14) is untouched.

### D2. The tail-calls decision (n1, option k1, a `ReturnCall` constructor), retested

`docs/decisions/2026-11-10-v08-shape-and-any-backend.md` rejected k1 partly because an `if` in operand position "is
outside what `Source::cps` covers", and said to revisit k1 if that changed. `cps` already covered it; with this spec the
gate's reading reaches it too, so the gate now accepts terms where a wrong `return_call` would hurt. What
still holds for k2: the gate checks the `Ins` list, where `call` and `return_call` mean the same, and the printer's
rule (`print.rs`, `tail_at`) fails safe, since an `If` passes tail position to its arms only when it is itself last, so
a call in a non-tail `If`'s arm prints `call`. The rule stays outside the kernel's check; `jit/tail_rule_tests.rs` runs
it under wasmtime over bodies with mid-body `If`s.

**Decide (D2, n1's option k1):**
Searched: tried dropping the question, but the decision doc names this change as its revisit trigger; nothing removed.
- b1 **Keep k2, update the reason** (recommended): the decision doc's k1 line records the above.
    - Pro: nothing changes in the trusted machine; Con: the tail choice stays outside the kernel's check, where a
      printer bug that wrote `return_call` in a non-tail arm would skip the continuation unseen by the gate.
- b2 **Revisit k1 as its own spec**: a `ReturnCall` constructor and its meaning.
    - Pro: the tail choice inside the check; Con: a machine change whose failure mode today is only stack depth.

## Checks

- Tests that flip to the new truth:
  - `proof/tests/baseline.rs#verdicts_match`: row A moves to `Accepted` in `VERDICTS`, so `census_gate_work` adds row
    A's line to `crates/tatic/tests/golden/gate_work_census.txt` (34 lines to 35). `BASELINE` is unchanged.
  - `proof/tests/baseline.rs#the_capturing_if_row_is_refused_at_its_non_tail_if` becomes "is read": its term has no
    unread position.
  - `proof/tests/gate.rs#what_cps_cannot_take_is_not_covered` loses its "an If in an operand" and "an If in a
    condition" cases. Its other cases and its `applies_like_eval` half stay.
  - `jit/tests.rs#an_operand_if_installs_through_the_chain` asserts `Accepted` and is renamed. It is the positive test
    for an operand `If`.
- New positive test in `proof/tests/gate.rs`: the condition term above, and the sweep's call-argument shape at k = 1,
  are `Accepted`, and (a new assertion) the JIT agrees with eval on them. One more term has a self call inside a non-tail
  `If`'s arm; the test reads `CompiledFragment::wat` and asserts the lines between that `if` and its `end` hold
  `call`, not `return_call` (D2).
- The cliff, in `proof/tests/gate.rs`: k = 11 summed operand `If`s is `NotCovered("over the work budget …")`, and k = 9
  (0.46 of the cap) is `Accepted`, and k = 30 is `NotCovered` within a wall bound (expected from the doubling seen to k = 12, since `build` runs
  under `within_work`; unmeasured past k = 12).
- Mutants of row A's specialised entry (`census_subject`, not `uncompiled` of the source text), in
  `proof/tests/gate_mutants.rs`. The entry is `0 < x; if (result i64) <alloc, store x, pack position 1> else <alloc,
  store x, pack position 2> end; return_call $c0`. Each mutant must be `Rejected` (expected layer Walk; the builder
  pins what the gate says and reports any mutant that is `Accepted`):
  1. the arms swapped;
  2. the comparison changed (`lt` to `le`);
  3. one arm's stored `x` replaced by a constant;
  4. the call after `end` dropped (layer Walk or Shape);
  5. the call after `end` aimed at position 3 (the entry, the only other width-1 position).
  A changed packed position is left out: commit `01874f1`'s rec-closure mutants cover it.
- The guards and the full suite, through the run wrapper.

## Docs

- `PARKED.md`: the entry replacement under D1.
- `docs/tier-cycle/15-the-jit-and-the-target-machine/`: a new section 40, "A non-tail If in the source reading: a
  spike" (cited by that name), holding the spike's table and the J0/J comparison, with its line in `docs/tier-cycle/README.md`.
- Doc 36 ("What blocks the last NotCovered rows"):
  - row A's line leaves the blockers table, as the `over_application` rows did;
  - the IF legend entry is marked resolved by the new section;
  - the sentence ending "`VERDICTS` reads 34 / 6 / 0" keeps its date, and a new sentence gives 35 / 5 / 0 as of
    the new section;
  - IF is dropped from row B's table line, from the paragraph saying row B "needs C and IF besides L" (with its clause about an `If` in argument position), and from the
    mechanism table's "(+2; `runtime_chosen` also needs IF)";
  - the mechanism row "a non-tail `If` through a join continuation" becomes a pointer to the new section.
- Doc 33: its sentence that row B "also needs the curried reading and a non-tail `If`" loses the `If`.
- `proof/gate.rs`: `parse`'s doc comment loses "only a tail position admits an `If`".
  `tatic-wasm/src/machine/source.rs`: `Src`'s doc comment loses "in tail position".
- `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`: D2's outcome, in n1's "Revisit k1" line (n1's reopening for
  tail self calls is unaffected: the loop form still uses `map_tail_calls`).

## End-state fit

- `proof/gate.rs#parse` reads by shape alone, like `cps`, the machine, the lowering and the gate's callee walks. That
  replaces the tail rule and deletes the flag and its plumbing.
- No new module, type or seam is added.
