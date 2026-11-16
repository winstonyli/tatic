### The abstract memory under the work cap: a spike (2026-11-16)

The question (v0.12 step 0, `docs/superpowers/specs/2026-11-15-capturing-closures-through-the-gate-design.md`, D2, D3, D5): do
the abstract memory (`Mem al nx ld st` binders, the source's memory continuation) and D2's v1 (the loop restart general in
scratch slots) fit under the gate's work cap (`proof/gate.rs#MAX_GATE_WORK`, 2^21 = 2,097,152, `tatic_kernel::work()` over
build + check, as `gate_work` counts it), before the real tasks commit to the design? Throwaway; patch
`docs/runs/2026-11-15/patches/v012-spike.patch` (applies to `8b6e2f5`); the worktree is deleted.

What the spike built (the least that gates one record): `Class::Mem11` and `Class::Mem20` with their constructors
(`ctor_list` 9 to 11, closed types in `Sort1`, `Unary` kept beside `Mem11`), the rows `alloc` (`\n mu. (al mu n, nx mu n)`),
`load` and `store`, the head telescope `.. R z Mem al nx ld st` (`head_tys`, `Machine::mem` a variable of it), the source's
memory continuation (`SrcFn` takes the memory and its continuation takes `(value, memory)`; `ret_s` is `V -> Mem -> R`; the
relation is `Id(R, km a mu, ks a mu)`; the return rule compares memories and the call rule compares the call's memory), and
v1 (`locals()`, `widen` over it, pad binders after `rel` in the motive, `hz` and the step, the motive's frame
`frame(ya ++ pad)`, `gn` applied at zeros, the call rule applying the law to `slots[mc..mc + pad]`). Shortcuts, all in the
patch: the memory marks are found as `R`'s position plus 2..6 (`At::after`) instead of threaded; the derived operand rule
replaces `takes_operand`; `machine/sim/tests.rs` and `loop_tests.rs` are switched off (they hand-build the old
continuations); the spike's `cps` takes the memory and passes it along (no source term touches it); the pad rule is a
static switch (`PAD_MODE`); `shape_check`'s `gets` bound is relaxed to the width plus the instruction count (the record
names slot 2 at width 2).

All counts are `tatic_kernel::work()`, deterministic; runs are in `docs/runs.md` (raw output in
`%LOCALAPPDATA%\claude-runs\tatic`), n = 64, release, `CARGO_TARGET_DIR` the main tree's `target`. The run `2026-11-16-v012-spike-doubling`
matched no test and is void; `-doubling-2` exits 101 on the moved golden, by design (its numbers are the ones above).

| case | accepted | build | check | total | of the cap |
|---|---|---|---|---|---|
| `doubling_12`, base (`gate_work_shape.txt`) | yes | 1,000,613 | 583,481 | 1,584,094 | 0.755 |
| `doubling_12`, with the binders (`2026-11-16-v012-spike-doubling-2`) | yes | 1,000,917 | 583,528 | 1,584,445 | 0.7555 |
| `$c0`-shaped law, unpadded (`2026-11-16-v012-spike-c0`) | yes | 6,355 | 4,885 | 11,240 | 0.0054 |
| `$c0`-shaped law, one literal-v1 pad | yes | 6,375 | 4,913 | 11,288 | 0.0054 |
| toy loop, one scratch slot written before its `br`, v1 (`2026-11-16-v012-spike-loop`) | yes | 4,936 | 5,530 | 10,466 | 0.0050 |
| the same loop without the scratch write (`2026-11-16-v012-spike-loop-baseline`) | yes | 4,747 | 5,445 | 10,192 | 0.0049 |

- The binders cost `doubling_12` 351 units (+0.022%); the smaller doublings move by 304 in build (`doubling_8`
  65,245 to 65,549). That is the doubling family only, which has few call sites: across the same run's 21
  `gate_work_shape` rows the call-heavy shapes move far more, `depth_1_width_64` most (890,324 to 987,197, +10.9%, +0.046
  of the cap, 0.47 of it in all), then `depth_3_width_8` and `c4` by tens of thousands; every row stays `Accepted`. The 31
  `Accepted` census rows were not measured here; Task 5's census is that check. The spike's `$c0`-shaped record is two parameters, `alloc 16`, `store b` at +0, `store a` at +8, and
  `(p << 32) | 1`, with a hand-built source; the walk matches every address term syntactically (both sides apply the same
  `al`, `nx`, `st` terms in the same order, D5). Swapping the two offsets is refused (`both return, with different values`),
  so the 11,240 is a law that bites.
- The literal v1 rule's extra pad on the `$c0`-shaped record (O3's comparison) is 48 units (+0.43%), so O3's refinement
  (pad only a record whose code holds a `Br`) saves almost nothing in work; it stays decided by what the walk can see, not
  by cost.
- **v1: accepted.** The toy loop is `\a. if a == 0 then 7 else (scratch := a; a := a - 1; br)` against `f (a - 1)`. With
  the pad binders the kernel accepts the motive `Pi d a mu km ks rel pad. Id(R, N H timeout Bm (frame(a ++ pad)) mu km, ..)`
  applied at the zero pad through `gn`; the pad binders cost 274 units (+2.7%) against the loop without the scratch write.
  Without the pads (mode 2) the walk refuses it: `body/else/then: at the call, padding slot 1 is not 0`, the failure D2
  predicts. So Task 10 builds v1, not D2's fallback.
- The `Unary` fold into `Mem11` (an operator that ignores the memory) stays deferred: the memory's largest cost seen is +0.046 of
  the cap (`depth_1_width_64`, which stays at 0.47), so folding the constructor away is a tidiness choice and not needed
  for room. The user may take
  it up when D3's row-application builder lands.

Calls the spec left open, made here: the source continuation threads `(value, memory)` in `SrcFn` itself (so `Src` terms
that do not touch memory pass it along, as `gate.rs#cps` now does); the relation stays one clause (`relate_fixed`), taking
the memory on both sides; a pad binder is a `V`, nested inside `g.binders`' callbacks (a `pad_tele`), not a new head
binder. None changes what a later task builds beyond what the plan already says.

Not measured: a source term that touches memory (no `Src` does until Task 5), the heap rows inside a closure-calling
record, and the whole gate at v1 on the six loops (Task 10's Step 5 is where that STOP stays).

### The row-application builder's deltas (v0.12 Task 3)

One `apply_row` (`machine/prog.rs`) now builds the guard and the application for the machine's `bin`, `cmp`, `un` and
the source reading's `Prim`, `If` comparator and `Apply`'s `shr_u` guard; the term is the same up to construction
order, so only the build count moves, by a few units (the check counts, `Accepted` verdicts and every `.wat` golden are
unchanged; sweep `builder` equals `u1`). `doubling_12` stays at 1,000,613 build + 583,481 check = 1,584,094 (0.755 of
the cap, unchanged).

| row | build before -> after |
|---|---|
| census: `gcd` | 4971 -> 4973 |
| `gcd_with_two_base_cases` | 5534 -> 5538 |
| `capturing_closure_loop`, `partial_application_loop` | 5200 -> 5202 |
| `closure_typed_loop_carried_parameter_loop` | 36124 -> 36128 |
| `inconsistent_arity_loop_carried_parameter_loop` | 43642 -> 43650 |
| `straight_line` | 4226 -> 4228 |
| `iterate` | 6468 -> 6470 |
| `non_tail_closure_carrying_recursion` | 37176 -> 37180 |
| `tail_recursive_loop_with_if_between_closures_self_call_arg` | 37572 -> 37578 |
| `tail_recursive_loop_with_pap_producing_root_self_call_arg` | 20301 -> 20303 |
| `inconsistent_arity_parameter` | 4520 -> 4518 |
| `inconsistent_arity_saturating_instance` | 6353 -> 6355 |
| `inconsistent_arity_under_applying_instance` | 38220 -> 38224 |
| `inconsistent_arity_iterate` | 9066 -> 9070 |
| `held_out_a`, `held_out_b` | 16711 -> 16713, 5487 -> 5489 |
| shape: `self_calls_1` | 4328 -> 4330 |
| `self_calls_4`, `_8`, `_16`, `_32`, `_64` | 19515 -> 19511, 29002 -> 28990, 51301 -> 51273, 109333 -> 109273, 279157 -> 279033 |
| `self_calls_16_tail_1920`, `self_calls_8_tail_3000` | 1071336 -> 1071308, 1238453 -> 1238441 |
| `c4` | 90085 -> 90103 |
| `depth_{1,2,3}_width_8`, `depth_1_width_{4,16,32,64}` | each +6 |

The largest move is `self_calls_64`, -124 (-0.04%); `c4` is the largest rise, +18.

### The binders in the statement, the walk and the source reading (v0.12 Task 5)

`Mem al nx ld st` is bound by the statement's head telescope and threaded through every call and return of the machine
walk and the source reading (`Hs = V^m -> Mem -> Ret_s -> R`, `ks a mu`); the classes `Mem11` and `Mem20` exist, no row
uses them. Runs `2026-11-16-v012-binders-census`, `-shape` (the moved numbers, exit 101 by design) and `-record`,
`-record2`, `-green`, `-green2` (the goldens recorded and re-run green); `verdicts_match`, `golden_wat` and sweep
`binders` (equal to `builder`) unchanged: no `.wat` golden moves, no verdict changes, every row stays `Accepted`.

- `doubling_12`: 1,000,913 build + 583,528 check = 1,584,441 (0.7555 of the cap), from 1,584,094 (+347, +0.02%); the
  spike measured 1,584,445 for the same shape.
- The 31 `Accepted` census rows total 930,908 (build + check), from 897,003 (+33,905, +3.8%); the largest row is
  `gcd_with_two_base_cases` at 65,097 (0.031 of the cap). Largest relative census rises: `gcd` +9.1% build (4,973 ->
  5,428) and `gcd_with_two_base_cases` +8.2% build (5,538 -> 5,994); largest absolute: `inconsistent_arity_loop_carried_parameter_loop`
  +2,537 build (43,650 -> 46,187), `closure_typed_loop_carried_parameter_loop` +2,353 (36,128 -> 38,481).
- The call-heavy shapes move most, as the spike predicted: `depth_1_width_64` 890,330 -> 986,417 (+96,087, +10.8%,
  0.470 of the cap in all), `depth_3_width_8` 306,020 -> 334,409, `c4` 128,081 -> 140,787; the self-call chains and the tail rows move by
  less than 1% (some fall: `self_calls_64` build 279,033 -> 268,344).

### Env words as leading frame slots (v0.12 step 1, Task 7)

A `Direct` record's captures are its leading slots `0..k`, a `Pointer` record's env word is slot 0 (an `i32` in the
header), `CallIndirect`'s operand is the callee's width (env word plus arguments), and the open direct call (a capturing
`Direct` callee) is read: `parse` reads a capture by the rank of its variable in `free_vars`, a parameter at
`width - 1 - v`, and `width_check` (`Rejected(Layer::Pairing)`) compares each record's width with `a + |free_vars|`
(`Direct`) or `a + 1` (`Pointer`). `oversized_source_with_a_shrinking_step` is `Accepted` and installs, `VERDICTS` 32 / 8.
Runs `2026-11-16-v012-step1-red` .. `-red3`, `-tests-b`, `-jit-d`, `-irfuzz`, `-fuzz`, `-oversized`, `-baseline`,
`-golden-check`, `-golden-record`, `-golden-gw`, `sweep-step1`, `sweep-diff-step1`, `loop-icount-step1`.

- `oversized`: build 22,261 + check 6,661 = 28,922 (0.014 of the cap). The inference of "What blocks the last NotCovered
  rows" held: BIG's record is never built, the statement is made from the entry and `$c0`.
- `doubling_12`: 1,000,913 build + 583,528 check = 1,584,441 (0.7555 of the cap), unchanged from the binders commit.
- The 32 `Accepted` census rows total 962,994 (build + check), from 930,908 over 31 (+32,086, of which `oversized` is
  28,922); the largest row is still `gcd_with_two_base_cases` at 65,097. The closure rows rise by a few hundred (the env
  word is one more slot and one more `local.get`): `non_tail_closure_carrying_recursion` 54,002 -> 54,653,
  `inconsistent_arity_under_applying_instance` 54,848 -> 55,855. The shapes with closure dispatch rise 2-3% (c4) and 1.8%
  (`depth_1_width_64` 986,417 -> 1,004,294, 0.479 of the cap; `c4` 140,787 -> 144,865).
- Goldens: the 16 `.wat` goldens that print a closure (the `$e`, `$env` and `$ty` ones) move, plus both gate-work goldens;
  no other `.wat`. The sweep `step1` (76 lines) differs from `binders` in one line: `oversized`, `NotCovered false Fast`
  -> `Accepted true Fast`. No `Rejected(Shape) -> NotCovered` move appeared.
- `loop-icount.sh step1`: 6132.60 instructions per iteration, installed (base 6131.68, +0.92, +0.015%).
- Machine twin: `machine/sim/tests.rs#factorial_in_the_pointer_layout_is_proved` (`shape_check`, `prove`, `holds` all
  `Ok`) and `call_dyn_finds_a_pointer_record_with_its_env_word`; the gate's `factorial_in_the_pointer_layout_is_accepted`.

### Step 2: scratch slots past the width, the head lowered once, v1 pads (v0.12 Task 10)

`Entry::locals()` is the width or one past the largest slot a `local.get` or `local.set` names, at any depth; the
lowering's allocator (`lower_wat.rs#FnCx`) hands slots out in stack order; the closure call's head is lowered once
into a slot (on the source side too: `Src::Apply` evaluates it once); a record that holds a `Br` takes its scratch
slots as pad binders (`sim.rs#pad`); `MAX_NEST`, `widest_call` and `nested`'s width clause are gone. Runs
`2026-11-16-v012-step2-red*`, `-tests-1`, `-tests-2`, `-tests-jit3`, `-tests-testing`, `-fuzz`, `-cap-census`, `-shape`,
`-verdicts`, `-golden-red`, `-golden-update`, `-census-update`, `-shape-update`, `-sweep`, `v012-loop-icount-step2`.

- The six loops of D2 stay `Accepted`, far under the cap (build + check, step 1 -> step 2): `iterate` 13,047 -> 13,964,
  `closure_typed_loop_carried_parameter_loop` 53,148 -> 52,152, `inconsistent_arity_loop_carried_parameter_loop` 64,239 ->
  60,950, `tail_recursive_loop_with_if_between_closures_self_call_arg` 53,713 -> 49,793, `inconsistent_arity_iterate`
  16,497 -> 17,538, `iterate_creating_a_closure_over_g` 14,353 -> 15,478. The head once removes the second head
  evaluation from the machine and from the source; a loop with a head slot pays the pad binders, a loopless one only
  the wider frame.
- A loopless closure-calling row: `twice` 9,469 -> 11,062 (+16.8%; the two head slots widen the frame and add four rows).
  `inconsistent_arity_saturating_instance` falls 12,460 -> 10,098. The 32 `Accepted` census rows total 949,242 (962,994
  before); the largest is still `gcd_with_two_base_cases` at 65,097.
- `doubling_12` is unchanged at 1,584,441 (0.7555 of the cap): it has no closure call. `depth_1_width_64` 1,004,294 ->
  1,147,235 (0.547 of the cap, +14%); `c4` falls
  144,865 -> 110,510 and `depth_3_width_8` 345,027 -> 188,810, because the nested calls no longer evaluate the head
  twice.
- A nested site is now linear in its arguments: `proof::tests::gate::gate_work_is_linear_in_sequenced_dispatches` counts
  `[3, 5, 7]` calls for one, two and three sequenced dispatches where it counted `[4, 10, 22]`.
- Goldens: all 29 non-`REJECTED` `.wat` goldens move (the four locals go, `(local i64)` per scratch slot, the head slot,
  `extend` right after `call $alloc`), and both gate-work goldens. The sweep `step2` (76 lines) equals `t1-printer`;
  no `Curried -> Fast` move and no term moves through the nesting. `loop-icount.sh step2`: 6132.90 instructions per
  iteration (step 1 6132.60, +0.30, +0.005%; the `Direct` loop has no scratch slot).
- `shape_check`'s bound is the width plus the body's instruction count, so a read past the width is no longer a shape
  rejection: the walk refuses a stale scratch read (`a_padding_slot_read_is_rejected` and the `local.get` index mutants of
  `gate_mutants.rs` now expect `Walk`).
