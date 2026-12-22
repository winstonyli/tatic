---
status: draft
---

# A nested `rec`'s own name as a value (design)

Draft for review (j4, 2026-12-19). Nothing is built; a throwaway spike ("Spike" below) answered the first risk.
It replaces the shape sketched in `PARKED.md`, "A `rec`'s self
binder as a value", which stays parked until this is approved.

## Why

A nested `rec` whose body uses its own name other than as an exact call at its own level (handed to a function,
returned, bound by a `let`, used under an inner lambda, called with more or fewer arguments) is declined and runs
interpreted. On the fuzz family typed by construction it is the first cause of decline; the counts this file cites
(936 nested, 268 entry, and the 936's split) are in `docs/tier-cycle/`, "The fold step (2026-12-11)", the sentences
on what declines the 257.

## Goal, non-goals

- Goal: a nested `rec`'s own name is an ordinary value to the compiler, the gate's reading and the gate's source
  reading, with no new machine row, no allocation for the name itself and no change to the call interface.
- Not the entry: a top-level `rec` is lowered `Direct`, has no table position and is called by the engine with its
  arguments alone, so its name stays no value. This design is additive toward either way of covering it later (the
  same read with a `Pointer` entry, or an eta wrap that makes the entry's `rec` a nested one; the wrap, spiked on
  this design's spike, takes 127 of the 268: `docs/tier-cycle/`, "The fold step (2026-12-11)", the r3 sentences).
  Decided 2026-12-21 (n1): nested only; `docs/superpowers/specs/2026-12-21-applied-entry-design.md` makes every
  entry's `rec` a nested one (measured in `docs/tier-cycle/`, "The applied entry (2026-12-21)").
- Not a cycle: a name handed to another function that calls it makes a call cycle between two positions, which
  `tatic-wasm` `machine/statement.rs#call_cycle` answers `NotCovered`. That check is unchanged.
- No rewrite: an unfold cannot stand in for the name (`docs/tier-cycle/`, "A rec's self as a value, and a PAP as a
  value: two spikes").

## The observation the design rests on

A closure word is `env << 32 | position` (`jit/lower_wat.rs#pack`). A function reached through the table gets its
env pointer in local 0 and never its own word. A function that takes its captures by pointer always has local 0 as
its env slot, even with no captures (then it is 0), records are not written after they are made, and a self call
hands local 0 on unchanged. So inside a `rec` at position p the word is `(extend (local.get 0)) << 32 | p`: the rows
`MakeClosure` already uses, no store, no heap. An inner closure that captures the name stores that word in its own
record like any other captured word, so no linked records are needed.

Two shapes with no new read were tried on paper and lose. The name as an ordinary capture needs a record that holds
its own address, and a record's cells are reads of the scope that makes it, which cannot name the record being made. A `MakeClosure` of the function's own
position built in the body cannot sit in an inner closure's env (an env is a list of reads), allocates at each use,
and still needs its own arm in the decompiler and both readings.

## Design

One new read, `ir::Read::SelfRef`, and one arm for it in each place a read is handled:

| Place | Change |
|---|---|
| `jit/ir.rs#Read` | add `SelfRef` |
| `jit/compile.rs#build_read` | `SelfRef` for the function's own name when `ctx.owner` is not the entry (today `Err(Why::OwnName)`); `BuildCtx` gains the entry's position |
| `jit/ir.rs#check_read` | `SelfRef` only in a recursive function (`f.is_rec`) |
| `jit/ir.rs#used_as_bare_value` | the positions packed by a `MakeClosure`, plus every function with a `SelfRef` in its body or in the env of one of its `MakeClosure` or `CallKnown` nodes; such a function takes its captures by pointer (its doc and its other reader, `testing/width_reach.rs#by_width`, follow) |
| `jit/lower_wat.rs#read` | in a `Pointer` function `SelfRef` is `local.get 0`, `extend`, `konst 32`, `shl`, `konst` own position, `or` (the rows of `pack`, which `read` cannot call); in a `Direct` function it is `Decline::Bug`. The entry is always `Direct`, so this one arm is the entry rule; also reached from `push_closure_env` |
| `verify/decompile.rs#var` | `SelfRef` is `Var(arity)`, in a recursive function only |
| `gate/reach.rs#Slots::var` | on the first read of a non-entry function's own name (walk index `w != 0`, position `w - 1`): a slot seeded with that position, kept in a new field of the function's slots, the position added to the reading's values and the slot marked when the arity is 2 or more, as the `Shape::Combinator` arm does (`var` takes `&mut self`); `gate.rs#build` then requires a `Pointer` record for it as for any value |
| `gate.rs#read_var` | the source of the same word, `or (shl (extend Param(0)) 32) position`, for a `Pointer` reading that is not the entry (today `None`) |

`gate.rs#build` refuses a module in which a function the reading holds as a value has a `Direct` record, so the
compiler's set (`used_as_bare_value`) must cover the reading's values; an extra `Pointer` record is not checked and
only costs an allocation. In test code `verify/decompile/tests.rs#shift` needs the arm and `testing/ir_fuzz.rs` a
case that draws the read.

An exact self call at the function's own level stays `SelfCall` (the loop form). A call of the name with another
argument count, or under an inner binder, is a `CallUnknown` whose head is the read: a table call whose class holds
the function's own position, and the reading's per-hop check decides its width like any closure call's. A function
that calls the read with two different argument counts is declined by the builder (`ir.rs#check_node` keys a callee's
arity by its read).

## What decides each term, unchanged

`typing::well_typed` first, then the reading's hop check and kind check, then `call_cycle`. Of the 936, the reading
with the name seeded as a closure leaves 487 with no cycle and no failed check: the ceiling this design can reach.

## Risks

- A call through the word is a table call, never the loop form, so recursion through the name uses the wasm stack
  where an exact self call loops. A deep-recursion test is owed: the spike compared no point where the wasm trapped.
- A capturing function that becomes `Pointer` because of `SelfRef` allocates a record at each known call. Only
  terms declined today change; a loop of such calls grows the heap until the entry returns.

## Spike (k1 and its control k2, 2026-12-19)

`docs/superpowers/spikes/2026-12-19-k1-self-ref-spike.patch` on `f9035ded`: the arms cut to the minimum (about 60
lines outside its test), run on the 487 terms of `docs/runs/2026-12-19/k1_terms.tsv` (run `2026-12-19-spike-k1-all`;
every term's line is `k1_spike_lines.tsv` beside it). The control, the reruns and the knobs they need are
`docs/superpowers/spikes/2026-12-19-k2-self-ref-control.patch` on `498deabc` (runs `2026-12-19-spike-k2-*`; results
`k2_mutants.tsv`, `k2_mutgrid.tsv`, `k2_bc.tsv`, `k2_decline.tsv`; scripts `k_spike_run.sh`, `k_control.sh`, `k2_*.sh`, of which the
recorded rows ran scratch copies).

- The gate resolves a call through the function's own word (`wrap (or (shl x 32) p)` is `p` for an env word `x` it
  knows nothing about) and the source side reads the same call: 451 of the 487 are `Accepted`, each well typed and
  with a `SelfRef` in its IR, 394 of them as the specialised term. None is `Rejected` and no builder bug fired.
- 32 are declined by the builder at a comparison as a value, at every attempt. 4 are `NotCovered` at the gate's work
  budget, all specialised: at 8 times the budget three are `Accepted` with specialisation on and three with it off
  (not the same three); with it off at the normal budget none is.
- Of the 451, 234 equal `eval` on a grid (5 values a parameter, 3 diagonal points from three parameters up). In 217 the wasm traps somewhere: in 99 at
  some points, and it equals `eval` at the others; in 118 at every point, so nothing was compared and their
  acceptance rests on the gate alone. `eval` at the first trap point timed out (93) or overflowed a 256 MB stack
  (124); of 40 of the 118 drawn at one seed, none answers at ten times every budget.
- Control over all 451: the word mis-built five ways (next position, local 1 for local 0, no shift, env half 0,
  shift 31) is `Rejected` on the same 437 each time and `Accepted` on the same 14, whose WAT does differ. In the two
  of the 14 read by hand the function holding the word is never called, or the word is passed on and never used;
  the other 12 rest on the grid (under four of the mutants 10 equal `eval`, one traps at every point and one at 15
  of 25). With local 1 the 14 modules are not valid wasm (4 seen refused by the engine, 10 by reading the WAT): the
  gate does not check a dead word's type (`PARKED.md`, "A module that is not valid wasm can be `Accepted`").
- The function lowered `Direct` is `Rejected` on 424 and leaves the WAT unchanged on 27; `SelfRef` decompiled as
  another variable fails translation validation on all 451, before the gate.
- With the spike on, `cargo test -p tatic` passes with no golden changed, the census replay of 1806 terms is equal
  in every column to the unpatched one, the work pins pass and the church-bv suite passes. Not run: the
  `tatic-kernel` tests.

## Tests

- One term per use (argument, result, `let`, inner lambda, over-application, under-application), each either
  `Accepted` and equal to `eval` on a grid or declined; none installed with a width mismatch.
- A `rec` with no captures, `Direct` today, holding a `SelfRef`, called both directly and through the table.
- One cycle term `NotCovered`; one entry term declined.
- Mutants in `gate/tests/gate_mutants.rs`, each `Rejected` on a term that uses the word: the wrong position in the
  pack, another local for local 0, the `shl` dropped, and the function lowered `Direct`.
- `ir::check` refuses `SelfRef` in a non-recursive function and the lowering answers `Decline::Bug` for one in a
  `Direct` function; a decompile round trip for a `SelfRef` captured by an inner lambda.

## Measure of done

- The j probe's family through the built pipeline: the 451 stay `Accepted` and well typed (a lower count is reported
  as a finding, not tuned), none `Rejected`, no builder bug of any kind; `typed_family.txt` is recorded again.
- The WAT of every term with no `SelfRef` is unchanged (the golden snapshots and the census replay), the church-bv
  suite passes, and `kernel::work()` on the census is within the A/A tolerance.

## End-state fit

- Location: the arms above, in the files that own each read today. No new module, row, record kind or pipeline step.
- Replaces: the refusal of the self slot in `build_read` and `Slots::var` (`Why::OwnName`) and in `read_var` (`None`).
- Deletes: the comments that say the self binder is no value (`gate.rs#read_var` and `#parse`, `reach.rs#Slots::var`,
  `compile.rs#build_read`, `shape.rs#free_vars`, `lower_wat.rs`'s module doc, and `ir.rs#check_acyclic`'s "the only
  way a function refers to itself"), and the `PARKED.md` entry, leaving a shorter one for cycles.

## Open decision

Whether to build at all. The spike removes the technical doubt; the need is fuzz terms only (no census row with a
`rec`, and no sample or corpus term, holds a nested own name as a value), so the trigger in `PARKED.md` is not met.
