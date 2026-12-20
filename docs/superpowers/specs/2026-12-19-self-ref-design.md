---
status: draft
---

# A nested `rec`'s own name as a value (design)

Draft for review (j4, 2026-12-19). Nothing is built; a throwaway spike (k1, "Spike" below) answered the first risk.
It replaces the shape sketched in `PARKED.md`, "A `rec`'s self
binder as a value", which stays parked until this is approved.

## Why

A nested `rec` whose body uses its own name other than as an exact call at its own level (handed to a function,
returned, bound by a `let`, used under an inner lambda, called with more or fewer arguments) is declined and runs
interpreted. No census row needs it. On the fuzz family typed by construction it is the first cause of decline once
comparisons as values are rare: 936 of 18296 terms at a nested own name, 268 at the entry's
(`docs/tier-cycle/`, "The fold step (2026-12-11)", the sentences on what declines the 257; run
`2026-12-19-grouping-j2-t4-cmp2`).

## Goal, non-goals

- Goal: a nested `rec`'s own name is an ordinary value to the compiler, the gate's reading and the gate's source
  reading, with no new machine row, no allocation for the name itself and no change to the call interface.
- Not the entry: a top-level `rec` has no table position, so its name stays no value (the 268).
- Not a cycle: a name handed to another function that calls it makes a call cycle between two positions, which
  `tatic-wasm` `machine/statement.rs#call_cycle` answers `NotCovered`. That check is unchanged (261 of the 936).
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
| `jit/compile.rs#build_read` | `SelfRef` for the function's own name when `ctx.owner` is not the entry (today `None`) |
| `jit/ir.rs#check` | `SelfRef` only in a recursive combinator, never in the entry (`check_func` and `check_read` are told which function is the entry) |
| `jit/ir.rs#used_as_bare_value` | the positions packed by a `MakeClosure`, plus every function with a `SelfRef` in its body or in the env of one of its `MakeClosure` or `CallKnown` nodes; such a function takes its captures by pointer |
| `jit/lower_wat.rs#read` | `SelfRef` is `local.get 0`, `extend`, then `pack(own position)`; also reached from `push_closure_env` |
| `verify/decompile.rs#var` | `SelfRef` is `Var(arity)`, in a recursive function only |
| `gate/reach.rs#Slots::var` | on the first read of a non-entry function's own name: a slot seeded with that function's own position, the position added to the reading's values and the slot marked when the arity is 2 or more, as the `Shape::Combinator` arm does (`var` takes `&mut self`); `gate.rs#build` then requires a `Pointer` record for it as for any value |
| `gate.rs#read_var` | the source of the same word, `or (shl (extend Param(0)) 32) position`, for a `Pointer` reading that is not the entry (today `None`) |

`gate.rs#build` refuses a module in which a function the reading holds as a value has a `Direct` record, so the
compiler's set (`used_as_bare_value`) must cover the reading's values; an extra `Pointer` record is not checked and
only costs an allocation. In test code `verify/decompile/tests.rs#shift` needs the arm and `testing/ir_fuzz.rs` a
case that draws the read.

An exact self call at the function's own level stays `SelfCall` (the loop form). A call of the name with another
argument count, or under an inner binder, is a `CallUnknown` whose head is the read: a table call whose class holds
the function's own position, and the reading's per-hop check decides its width like any closure call's.

## What decides each term, unchanged

`typing::well_typed` first, then the reading's hop check and kind check, then `call_cycle`. With the name seeded as a
closure the probe's reading split the 936 into 126 that fail the hop check, 62 that stop at another unread call, 261
with a cycle and 487 with none (the name a plain value in 261, under an inner binder in 160, both in 54,
over-applied in 12). The 487 is a ceiling from the reading alone: the probe compiled and gated none.

## Risks

- Answered by the spike: the gate resolves a call through the function's own word (`wrap (or (shl x 32) p)` is `p`
  for an env word `x` it knows nothing about), and the source side reads the same call.
- A call through the word is a table call, never the loop form, so recursion through the name uses the wasm stack
  where an exact self call loops. On a grid of small arguments the spike found `eval` not answering either at the
  first point of each term where the wasm trapped; a deep-recursion test is still owed.
- A capturing function that becomes `Pointer` because of `SelfRef` allocates a record at each known call. Only
  terms declined today change; a loop of such calls grows the heap until the entry returns.

## Spike (k1, 2026-12-19)

`docs/superpowers/spikes/2026-12-19-k1-self-ref-spike.patch` on `f9035ded`: the eight arms cut to the minimum (about
60 lines outside its test), run on the 487 terms of `docs/runs/2026-12-19/k1_terms.tsv` (run
`2026-12-19-spike-k1-all`, whose log keeps only the last lines; every term's line, its source cut at 100 characters,
is `docs/runs/2026-12-19/k1_spike_lines.tsv`; scripts `k_spike_run.sh` and `k_control.sh` beside the j ones).

- 451 of the 487 are `Accepted`, each well typed and each with a `SelfRef` in its IR; 32 are declined by the
  compiler, each holding a comparison outside an `if` condition (read by pattern, not by the decline point); 4 are
  `NotCovered` at the gate's work budget. None is `Rejected` and no builder bug fired.
- Of the 451, 234 equal `eval` on a grid of 3 to 5 values a parameter; in the other 217 the wasm ran out of stack or
  fuel at some point and `eval` did not answer at the first such point either (the term loops through its own name).
  At every point the wasm answered, it equals `eval`; the later points where it did not answer were not compared.
- Control (run `2026-12-19-spike-k1-control`, first 12 terms): with the next position packed, or local 1 read for
  local 0, all 11 terms that reach the gate are `Rejected`; as built, the same 11 are `Accepted`.
- Four tests named as at risk pass (`rec_closure_value_mutants_are_rejected`, the capturing self-recursive
  combinator, the env slot past the self binder, `baseline::verdicts_match`). Not run: the WAT goldens, the census
  replay, the church-bv suite, `kernel::work()`.
- What the table above misses: `reach.rs`'s per-function slots need a field for the name's slot, and
  `compile.rs#BuildCtx` needs the entry's position. The spike left `ir::check` without the entry rule.

## Tests

- One term per use (argument, result, `let`, inner lambda, over-application, under-application), each either
  `Accepted` and equal to `eval` on a grid or declined; none installed with a width mismatch.
- A `rec` with no captures, `Direct` today, holding a `SelfRef`, called both directly and through the table.
- One cycle term `NotCovered`; one entry term declined.
- Mutants in `gate/tests/gate_mutants.rs`, each `Rejected`: the wrong position in the pack, another local for
  local 0, the `shl` dropped, and the function lowered `Direct`.
- `ir::check` refuses `SelfRef` in the entry and in a non-recursive function; a decompile round trip for a `SelfRef`
  captured by an inner lambda.

## Measure of done

- The j probe's family through the built pipeline: the 451 of the 487 the spike saw `Accepted` stay `Accepted` and
  well typed (a lower count is reported as a finding, not tuned), none `Rejected`, and no builder bug of any kind.
- The WAT of every term with no `SelfRef` is unchanged (the golden snapshots and the census replay), the church-bv
  suite passes, and `kernel::work()` on the census is within the A/A tolerance.

## End-state fit

- Location: the arms above, in the files that own each read today. No new module, row, record kind or pipeline step.
- Replaces: the `None` for the self slot in `build_read`, `Slots::var` and `read_var`.
- Deletes: the comments that say the self binder is no value (`gate.rs#read_var` and `#parse`, `reach.rs#Slots::var`,
  `compile.rs#build_read`, `shape.rs#free_vars`),
  and the `PARKED.md` entry, leaving a shorter one for the entry's own name and for cycles.

## Open decision

Whether to build at all. The spike removes the technical doubt; the evidence of need is still fuzz terms only, and
the trigger in `PARKED.md` (a census row or hot term) is not met.
