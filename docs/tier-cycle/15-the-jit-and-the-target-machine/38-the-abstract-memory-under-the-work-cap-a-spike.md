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
