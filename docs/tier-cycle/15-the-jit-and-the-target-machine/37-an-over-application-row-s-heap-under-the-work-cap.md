### An over-application row's heap under the work cap: a spike (2026-11-15)

The question (a3, for decision z1): with the heap modelled, does the machine side of
`over_application_if_between_closures` fit under the gate's work cap (`proof/gate.rs#MAX_GATE_WORK`, 2^21), counted as
`tatic_kernel::work()` over build + check? Throwaway; patch `docs/superpowers/spikes/2026-11-15-a3-heap-work-spike.patch`
(applies to `b3a54e5`); reverted. Machine side only: `Mem = V x Heap`, load, store and alloc rows, the address lemmas
ported from "The heap across a non-tail call, and an older record: a spike" (associativity, cancellation, region) and
a walk that decides each address test; hand-written laws, no source reading. Runs `2026-11-15-a3-table` and the
verifier's `2026-11-15-a3v-table` (every count repeated to the unit, each case twice on a cold memo).

The emitted code (the JIT's own lowering, test `a3_dump_over_application_row` in the patch): pos0 (arity 2) allocates
16 bytes inside each `If` arm into `$envtmp`, stores `b` at +0 and `a` at +8 and returns `(env << 32) | idx`; pos1 and
pos2 (arity 1, `Pointer`) load `a` and `b` back through `$env`; the entry calls pos0 twice and dispatches with
`call_indirect` on the older record's env. The host resets the allocation pointer to 0 before every call
(`needs_hp_reset`), so the entry's starting pointer `hp0` is the literal 0 in the live program.

| case, n = 64 | build | check | total | of the cap |
|---|---|---|---|---|
| C1: pos0's allocation and stores | 1,072 | 31,208 | 32,280 | 0.015 |
| C2: pos1's two loads through `$env` | 9,033 | 11,603 | 20,636 | 0.010 |
| C3: the entry, packed word, `hp0` = 0 | 398,797 | 143,470 | 542,267 | 0.26 |
| C3: bare word, `hp0` a variable | 3,778,008 | 2,295,201 | 6,073,209 | 2.9 |

- **With `hp0` = 0 it fits**: 0.26 of the cap for the faithful program, against 64,373 for the largest `Accepted`
  census row (`gcd_with_two_base_cases`), so about 8 times the largest row, leaving about three quarters of the cap
  for the source side, which this spike does not measure. Every address is then a literal: the walk decides all 20
  of the packed case's address tests by computation and uses no lemma (15 of 15 for the bare word; the run's `err.log`
  prints the split), so the ported address lemmas are not needed.
- **With `hp0` a variable it does not**: 2.9 times the cap for the simpler bare word, a lower bound. Lemma building is
  3.55 M of the 3.78 M build (associativity 1.96 M, cancellation 1.07 M, region 0.47 M), and the check alone, 2.30 M, is
  over the cap, so neither a lemma library shared across gate runs nor composing C3 from C1 and C2 would bring it under
  (inference, not tested). The packed word with a variable `hp0` is refused by the walk: the unpacked env,
  `wrap(shr_u(or(shl(extend hp0, 32), i), 32))`, is not convertible to `hp0` without a pack/unpack lemma and a premise
  `hp0 < 2^32` (inference from the refusal).
- **Controls**: a wrong offset, a dropped store and a read of the newer record instead of the older are each rejected
  at n = 8, 24 and 64, by the kernel or by the walk.
- **Not covered**: `over_application_if_between_closures_of_params` (symbolic arguments keep both `If` arms, about four
  paths; inference: up to about 4 x 0.18 of the cap with `hp0` = 0, borderline, unmeasured); the source side; offsets
  as immediates (modelled as `const; add`); the allocator's bounds (a pure bump). The spike's `call_indirect` change,
  putting the env word in a frame slot, broke two `sim` tests (`padding slot 1 is not 0`), so a frame slot for `$env`
  needs the padding rule changed with it.

**The second row, and the head lowered once (h2).** Patch `docs/superpowers/spikes/2026-11-15-h2-of-params-spike.patch`
(applies to `29d7a99`, the a3 patch inside); runs `2026-11-15-h2-final2` and the verifier's
`2026-11-15-v2-h2-verify1`; same counting, n = 64, packed word, `hp0` = 0. The `_of_params` row emits the same records;
its entry passes symbolic arguments, so the `If` on `0 < p` stays a choice, and since both calls of the head pass the
same arguments to the same allocation pattern the outer choice's arms are one term, collapsed by a new lemma
`CH b Z Z = Z` (given the bit is a boolean). "Lowered once" is the entry hand-written with the head's word computed
once into a scratch frame slot past the parameters (one allocation).

| case, n = 64 | build | check | total | of the cap |
|---|---|---|---|---|
| literal row, lowered twice (C3 above) | 398,797 | 143,470 | 542,267 | 0.26 |
| `_of_params`, lowered twice, the bit's witness built from `GoodBv p` | 906,516 | 267,944 | 1,174,460 | 0.56 |
| literal row, lowered once | 197,838 | 114,716 | 312,554 | 0.15 |
| `_of_params`, lowered once | 433,015 | 163,377 | 596,392 | 0.28 |

- Lowering the head once about halves the machine side (0.58 and 0.53 of the twice-lowered totals) and needs no
  same-arm collapse, which works only because the two calls pass equal arguments.
- The symbolic data, not the heap, drives the `_of_params` cost: every address test is still decided by computation
  (33 of 33 lowered twice, 23 of 23 once).
- Controls (wrong offsets, swapped arms, the newer record) are rejected; for the kernel's rejections the verifier also
  checked that the same deviant code with the answer it really computes is accepted, so each rejection is the
  answer's.
- Not measured: the source side, which must fit in what is left (0.44 of the cap for `_of_params` lowered twice, 0.72
  once).

So z1 can rely on the host's reset (`hp0` = 0 as a stated precondition of the statement) and should not plan on a
symbolic allocation pointer; a row that allocates in a loop body would need a cheaper address reasoning than these
lemmas.

The abstract memory that replaces the opaque `Mem`, and v1 for the scratch slots, were then measured: "The abstract memory under the work cap: a spike" (the memory costs `doubling_12` 0.02% of the cap and the most call-heavy shape row 0.046 of it, and v1 is accepted).

Measured at v0.12 step 3 (the memory rows, `Record` and `Op` in the source reading; runs `2026-11-16-v012-step3-cap-census`
and `-cap-shape`): `over_application_if_between_closures` is `Accepted` at build 44,982 + check 15,842 = 60,824 (0.029 of the
2,097,152 cap) and `over_application_if_between_closures_of_params` at 47,731 + 16,516 = 64,247 (0.031), against the
spike's 0.15 and 0.28 (lowered once, a hand-written entry); `doubling_12` stays 1,000,913 + 583,528 = 1,584,441
(0.7555), the shape golden unmoved.
