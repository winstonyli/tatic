---
status: draft
---

# A nested `rec`'s own name as a value (design)

Draft (2026-12-19, revised 2026-12-21). Nothing is built; throwaway spikes ("Spike") answered the risks. It replaces `PARKED.md`, "A `rec`'s self binder as a value", which stays parked until this is approved. Build
it after the applied entry (`docs/superpowers/specs/2026-12-21-applied-entry-design.md`), which its counts and tests need.

## Why

A `rec` whose body uses its own name other than as an exact call at its own level (under an inner lambda, called
with more or fewer arguments, or answered as a closure) is declined at `OwnName` and runs interpreted. On the typed
family (1918 terms, every term applied) 138 are declined there and 1737 are `Accepted` (as recorded on 2026-12-21; see "Measure of done"); the spike, each term wrapped
as its applied form in the source, makes 1814 `Accepted` (`docs/tier-cycle/`, "The applied entry (2026-12-21)"). The name let-bound, chosen by an `if` or passed on
to a caller never compiled with a self reference there: it is contracted away or a call cycle.

## Goal, non-goals

- Goal: a nested `rec`'s own name is an ordinary value to the compiler, the gate's reading and the gate's source
  reading, with no new machine row, no allocation for the name itself and no change to the call interface.
- Nested only (decided 2026-12-21, n1): a root `Rec` compiled as written (`try_compile`) whose own name is used as a
  value stays declined as `OwnName`, as today; the applied entry makes every installed `rec` a nested one, so the
  design needs no rule for the entry beyond the reading's one test (`Slots::var`, below).
- Not a cycle: a name handed to a function that calls it is a call cycle, `NotCovered` by
  `machine/statement.rs#call_cycle`, unchanged.
- No rewrite: an unfold cannot stand in for the name (`docs/tier-cycle/`, "A rec's self as a value, and a PAP as a
  value: two spikes").

## The observation the design rests on

A closure word is `env << 32 | position` (`jit/lower_wat.rs#pack`). A function reached through the table gets its
env pointer in local 0 and never its own word. A function that takes its captures by pointer always has local 0 as
its env slot, even with no captures (then it is 0), records are not written after they are made, and a self call
hands local 0 on unchanged. So inside a `rec` at position p the word is `(extend (local.get 0)) << 32 | p`: the rows
`MakeClosure` already uses, no store, no heap. An inner closure that captures the name stores that word in its own
record like any other captured word, so no linked records are needed.

Two shapes with no new read lose on paper: a capture needs a record that holds its own address; a `MakeClosure` of the
function's own position allocates at each use and needs its own arm in the decompiler and both readings.

## Design

One new read, `ir::Read::SelfRef`, and one arm for it in each place a read is handled:

| Place | Change |
|---|---|
| `jit/ir.rs#Read` | add `SelfRef` |
| `jit/compile.rs#build_read` | `SelfRef` for the function's own name, with no entry test and `BuildCtx` unchanged: `compile.rs#build` runs `reach::closures` first, so a root `Rec` that reads its own name is declined `OwnName` by the reading before the builder sees it (today `Err(Why::OwnName)` for all) |
| `jit/ir.rs#check_read`, `#check` | `SelfRef` only in a recursive function (`f.is_rec`); `check` refuses one in `m.entry` (a check failure is a decline, never a panic: the entry is always lowered `Direct` and, with no combinator index, can never be in `used_as_bare_value`; `testing/ir_fuzz.rs` builds recursive entries) |
| `jit/ir.rs#used_as_bare_value` | the positions packed by a `MakeClosure`, plus every function with a `SelfRef` in its body or in the env of one of its `MakeClosure` or `CallKnown` nodes; such a function takes its captures by pointer (its doc and its other reader, `testing/width_reach.rs#by_width`, follow) |
| `jit/lower_wat.rs#read` | in a `Pointer` function `SelfRef` is `local.get 0`, `extend`, `konst 32`, `shl`, `konst` own position, `or` (the rows of `pack`, which `read` cannot call); also reached from `push_closure_env`. `(SelfRef, Direct)` is an `unreachable!` arm (the spike's `(SelfRef, _)` emitted `local.get 0`), unreachable because `ir::check` passed: every combinator with a `SelfRef` is in `used_as_bare_value`, hence `Pointer`, and `check` refuses one in the entry |
| `verify/decompile.rs#var` | `SelfRef` is `Var(arity)`, in a recursive function only |
| `gate/reach.rs#Slots::var` | the one entry test (`gate()` is public and takes any fragment, so the reading must not lean on the compiler): on the first read of a function's own name at walk index `w != 0` (position `w - 1`; at `w == 0`, the entry, it falls through to `Why::OwnName`, which also avoids the `w - 1` underflow): a slot seeded with that position, kept in a new field of the function's slots, the position added to the reading's values and the slot marked when the arity is 2 or more, as the `Shape::Combinator` arm does (`var` becomes `&mut self`); `gate.rs#build` then requires a `Pointer` record for it as for any value. `reach.rs` stays free of compile code (`gate/tests/gate_shapes.rs#the_width_check_shares_no_code_with_the_builder`) |
| `gate.rs#read_var` | the source of the same word, `or (shl (extend Param(0)) 32) position`, for a `Pointer` reading, else `ensure(.., OwnName)`; no entry test, the reading declined the entry before `read_var` runs (today `Err(OwnName)`) |

`gate.rs#build` refuses a module in which a function the reading holds as a value has a `Direct` record, so the
compiler's set (`used_as_bare_value`) must cover the reading's values; an extra `Pointer` record is not checked and
only costs an allocation. Test code: `verify/decompile/tests.rs#shift` needs the arm, `testing/ir_fuzz.rs` a case.

An exact self call at the function's own level stays `SelfCall` (the loop form). A call of the name with another
argument count, or under an inner binder, is a `CallUnknown` whose head is the read: a table call whose class holds
the function's own position, and the reading's per-hop check decides its width like any closure call's. A function
that calls the read with two different argument counts is declined as `Width` by the reading, before the IR
(`ir.rs#check_node` keys a callee's arity by its read and is the backstop).

## What decides each term, unchanged

`typing::well_typed` first, then the reading's hop check and kind check, then `call_cycle`. Of the 138 `OwnName`
terms 71 become `Accepted`, 44 a call cycle, 21 `Width` and 2 `CmpValue`; 6 of the 15 `ShortRec` terms also become
`Accepted`, so the 77 gained are the 77 that hold a self reference (`q5_selfref.tsv`, columns `selfref` and `gained`,
`docs/runs/2026-12-21/`). The 47 call cycles that remain (44 and 3) are not this design's.

## Risks

- A call through the word is a table call, never the loop form, so recursion through the name uses the wasm stack.
  Measured (`docs/tier-cycle/`, "The applied entry (2026-12-21)"): three terms answer at depth 8000 and trap
  (`StackOverflow`) at 10000, in tail position too, where `eval` answers 10^5 (an exact self call: 30000 not tail,
  10^6 tail). The engine returns the trap as its answer and the install's samples are at most 12 deep. Policy: an
  installed term may trap where the interpreter answers (the class exists at 40000 for an exact non-tail call). The
  engine's Wasm stack limit follows the thread that builds it (decision s1; same section), so those depths are the floor's.
- A capturing function made `Pointer` by `SelfRef` allocates a record at each known call: a tail loop of such calls
  grows the heap 8 to 112 bytes an iteration and two of five terms trap at the third wrap of the allocation pointer
  (same section); an installed term past a wrap can also answer wrongly with no trap (same section; `PARKED.md`, "Allocator bounds and the 32-bit allocation pointer", has the limits).

## Spike (k1 and its control k2, 2026-12-19)

`docs/superpowers/spikes/2026-12-19-k1-self-ref-spike.patch` on `f9035ded`: the arms cut to the minimum (about 60
lines outside its test), run on 487 terms (`docs/runs/2026-12-19/k1_terms.tsv`, lines in `k1_spike_lines.tsv`). The
control is `docs/superpowers/spikes/2026-12-19-k2-self-ref-control.patch` on `498deabc` (runs `2026-12-19-spike-k2-*`,
results `k2_*.tsv`). The rerun on main is `docs/superpowers/spikes/2026-12-21-k1-self-ref-on-main.patch`: it wraps each
term as its applied form in the source (it predates the built applied entry), and its throwaway test needs porting to
`Compiled::term` and the count.

- The gate resolves a call through the function's own word (`wrap (or (shl x 32) p)` is `p` for an env word `x` it
  knows nothing about): of 487, 451 were `Accepted`, none `Rejected`, no builder bug.
- Of the 451, 234 equal `eval` on a grid. In 217 the wasm traps somewhere (99 at some points, 118 at every point, so
  those rest on the gate alone); `eval` at the first trap point timed out (93) or overflowed a 256 MB stack (124): no
  point was seen where the wasm trapped and `eval` answered.
- Control over all 451: the word mis-built five ways (next position, local 1 for local 0, no shift, env half 0,
  shift 31) is `Rejected` on the same 437 each time and `Accepted` on the same 14, whose WAT does differ: a dead
  word, or resting on the grid; with local 1 they are not valid wasm (`PARKED.md`, "A module that is not valid wasm
  can be `Accepted`"). The function lowered `Direct` is `Rejected` on 424 (WAT unchanged on 27); `SelfRef`
  decompiled as another variable fails translation validation on all 451. Not rerun on the applied-entry build.
- With the spike on, `cargo test -p tatic` passes with no golden changed (`tatic-kernel` tests not run).

## Tests

- One term per use, from `docs/runs/2026-12-21/q5_selfref.tsv`'s gained terms (argument, result, `let`, inner lambda,
  over- and under-application): `Accepted` and equal to `eval` on a grid, or declined; none installed with a width mismatch.
- A capture-free `rec` (`Direct` today) holding a `SelfRef`, called directly and through the table: a hand-built `ir_fuzz` module.
- One cycle term `NotCovered`: `gate_reach.rs`'s `((lam (g) (g 0)) f)` term, if it lands there.
- Mutants in `gate/tests/gate_mutants.rs`, each `Rejected` on a term that uses the word: the wrong position in the
  pack, another local for local 0, the `shl` dropped, and the function lowered `Direct` (a WAT edit).
- `ir::check` refuses `SelfRef` in a non-recursive function and in the entry (a recursive one included); a decompile round trip for one.
- Deep recursion: terms 19 to 21 of `docs/runs/2026-12-21/k3_terms.txt` at depths 1000, 2000 and 4000, each equal to
  `eval` (the only pin; the trap depth is a measurement, not a pin).
- Heap: a 10^6-iteration exact tail loop calling a capturing `Rec` with a `SelfRef`, against the same without one: `hp`
  is 56 bytes a call against 8 (`docs/runs/2026-12-21/q5_terms.txt`, lines 3 and 9, terms 0 and 3; `q5_gridA.tsv`), both equal `eval`. Pins
  that flip, to whatever the run shows (not asserted `Accepted`; a call cycle is possible): the two `OwnName` terms of `gate/tests/gate_reach.rs`, and `typed_family.txt`.

## Measure of done

- The typed family (`typed_family.txt`, 1918 terms) with every term applied: `Accepted` 1737 to 1814 (the
  wrapped-source figure, to be reached on the built applied entry), none `Rejected`, no builder bug, no term `Accepted`
  before lost; `typed_family.txt` is recorded again. Both figures are of the family as drawn on 2026-12-21: a563ad05
  (2026-12-26) recorded it again after comparisons became values (the same 1918 terms), and it now has 1766 `Accepted` and 138 `OwnName` of its
  1918 terms (`crates/tatic/tests/golden/typed_family.txt`), so the figure to reach is not measured on it.
- The eval grid runs on the 77 new terms, trap counts reported. The WAT of every other term is unchanged (golden
  snapshots, census replay), the church-bv suite passes, and `kernel::work()` on the census is within the A/A tolerance.

## End-state fit

- Location: the arms above, in the files that own each read today. No new module, row, record kind or pipeline step.
- Replaces: the refusal of the self slot in `build_read` and `Slots::var` (`Why::OwnName`) and in `read_var` (`None`).
- Also touched: the `docs/TOUR.md` decline-cause glossary entry, and a finding in `docs/tier-cycle/`, "The applied
  entry (2026-12-21)".
- Deletes: the comments that say the self binder is no value (`gate.rs#read_var` and `#parse`, `reach.rs#Slots::var`,
  `compile.rs#build_read`, `shape.rs#free_vars`, `lower_wat.rs`'s module doc, and `ir.rs#check_acyclic`'s "the only
  way a function refers to itself"), and the `PARKED.md` entry, leaving a shorter one for cycles.

## Open decision

Whether to build at all, the user's. Benefit: 77 more `Accepted` of 1918, all fuzz terms, none on a census row; cost:
the trap depth above; the 47 call cycles are untouched. The trigger in `PARKED.md`, "A `rec`'s self binder as a
value", is not met; the applied entry it builds on has landed.
