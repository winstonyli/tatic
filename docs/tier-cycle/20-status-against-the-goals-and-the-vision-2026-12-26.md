## Status against the goals and the vision (2026-12-26)

A read-only survey at 59ab9587 (main c3905948 plus one doc commit), 514 commits after the survey of 2026-11-26
(`docs/tier-cycle/`, "Status against the goals and the vision (2026-11-26)", taken at 62cc876): 166 of them up to
v0.15.0 (2026-12-03) and 348 after it. Five readers, each checked by a second reader against the files and git
(workflow `wf_df9e468d-c6c`). This section holds what changed; the facts stay in the sections cited. The goals are in
`ROADMAP.md`, "Goals".

### Where the effort went
- **By commit subject** (one reader's classification of the 514 subjects, not rechecked, so a reading and not a
  count): goal 1 about 245, goal 2 about 193, tooling, guards and docs about 46, source syntax 16, goal 3 none. The
  last commit under `crates/church-bv/` was of 2026-12-10 when this was written (the path's git log; the later ones
  there are the `and` and `xor` operator rows, 6e66ff5d, the class table's prover and its deletion, b241d164 to
  08c848f3 in v0.17 and v0.18, all goal 1, and the v0.19 cleanup); from then on the work is goal 1.
- **Goal 1** landed, in order: the gate as the one prover, installing on its `Accepted` alone (3871cf3c, 2026-12-05);
  the distribute step, which took the 1806-term census replay through the pipeline from 1619 to 1801 `Accepted` at
  the production cap (`docs/tier-cycle/`, "The distribute step (2026-12-11)"); the fold step, 1801 to 1805
  (`docs/tier-cycle/`, "The fold step (2026-12-11)"); binder grouping in the reading (2026-12-15 and 12-16, no new
  census row); the applied entry, which took the pinned typed family from 1390 to 1737 `Accepted` of 1918, and with
  it the allocator's bounds and the guard by class (`docs/tier-cycle/`, "The applied entry (2026-12-21)"). The table
  of named census rows (`gate/tests/baseline.rs`) is 41 rows, 40 `Accepted`, 1 `NotCovered`, 0 `Rejected`.
- **No milestone stood behind any of it.** `ROADMAP.md` has said since 2026-12-03 that no milestone is set after
  v0.15, and that covers all 348 commits after the tag. The census replay and the typed family are mostly generated
  terms; nothing in the repo records a named program that asked for the fragment they widened (an inference from
  that absence).
- **Work with no caller**: 13 commits of 2026-12-24 to 12-26 whose subjects end in "(probe)" measure the first
  compiled call after a gap, an effect whose own entry says no caller measured needs it (`PARKED.md`, "The first
  compiled call after a gap is slow, and tatic does nothing about it"); the short-thread path before them has a
  trigger and no caller either (`PARKED.md`, "A short thread's calls cost a second compile and instance, and a thread
  under 768 KiB pays the fiber on every call").
- **Goal 2** landed the mined-law check proving all 250 laws of its held-out check (v0.14.0, 2026-12-01) and the
  staged class table (`docs/tier-cycle/`, "The staged class table under rules mined for it: the gate passes,
  held-out M 15% lower over both arms' held files (staged gate, 2026-12-08)"). Nothing became learned: the rule set
  and the class table's representatives are still the whole learned side (`docs/learned-vs-fixed.md`). Vocabulary
  growth, the premise goal 2 names, still has no test that mines an operator; the only steps toward it are counts
  for a ninth operator added by hand (`docs/tier-cycle/`, "A ninth operator in the class table is table reach, at a
  17th of size 11's classes (p1, r1, t1, 2026-12-06)"), and `lt` on top stays off by default (`PARKED.md`, "Serve
  `lt` on top by default").
- **Goal 3** is unchanged: held, no model code in any crate, no claim source with costly labels
  (`docs/tier-cycle/`, "No claim source with room for a model").

### Against the long-term vision
The table of the 2026-11-26 survey, row by row, at 59ab9587:

| Point | Since 2026-11-26 |
|---|---|
| No builtins | unchanged in the source language (`lang/term.rs#PrimOp`: the same eight Int operators); the kernel has four primitive formers, one fewer (W, Sup and WRec deleted 2026-11-30, eb460a53) |
| Terms as sequents over resources and environment | unchanged: absent, decided against (`docs/decisions/2026-11-30-a-more-novel-kernel.md`, `docs/decisions/2026-12-06-sequent-paper-check.md`) |
| The target machine as a term | unchanged: a program is a kernel term, the instruction table is a Rust table, and wasm's is the only table outside test code |
| Maps from operations to instruction sequences | unchanged: a proof per program by the gate |
| Learned, cached compilations | unchanged in kind: outcomes are cached in memory, now keyed by the term's hash and the call's argument count (41b082bc); none is learned |
| Computation = compilation = verification | one step closer inside the JIT: the model provers are deleted and the gate is the one prover (3871cf3c); the specialiser, the gate and the miner are still separate pipelines |

No row closed. The largest gap is still the one the last survey named: builtin Int operators and a fixed target.

### Where goals 1 and 2 could meet
The mined rules still find no work in the JIT's programs: the four probes of 2026-10-17 to 2026-11-01 (all
reverted; the one of 2026-10-31 at width 4 on church-bv's terms, the others on the JIT's own terms) are the only measurements, and where a gain was found it came from the class table,
not from mined rules (`docs/tier-cycle/`, "Other ways to join the JIT and the loop"). Neither half of the trigger has
fired (`PARKED.md`, "Compile hot transformations, with learned compilations (lowering rules mined by target cost)",
which waited behind `PARKED.md`, "Widening the compilable fragment: more primitives", an entry deleted when v0.16 was tagged). What moved: `lt_u`, `shl`, `shr_u` and
`or` exist as machine rows with no `PrimOp` (`and` and `xor` have no row), the narrow check takes shifts since
2026-11-27, and a shift with a variable count costs the gate 25 to 33% of `Mul`'s work (`docs/tier-cycle/`, "A shift
in the source language, a spike (h3, 2026-11-26)"). The operator sets differ both ways: church-bv has `and`, `or`,
`xor`, shifts by one and an unsigned `lt`; the JIT has `mul`, `div`, `mod`, `le`, `eq` and a signed `lt`.

Of the last survey's candidates, the proved tail call is decided against (2026-12-06, `PARKED.md`, "A proved tail
call"), and the shift's spelling is settled by the prefix text (an operator is named by its row).

### The milestone after v0.15
Decided by the user on 2026-12-26 from five candidates put to them with this survey. Chosen: the source language gains
the church-bv corpus's operators and the 25 routines of `docs/corpora/hd-own/cases.txt` install from source text
(`ROADMAP.md`, v0.16). It uses nothing learned by itself; it is the operators and the workload that the trigger above
waits on. The other four, each with what it lost on:
- The class table as a checked step of the specialiser, rewriting a subterm to its class's representative: the one
  candidate that puts a learned part to work in goal 1, and the part that measured a gain. It needs v0.16's operators
  and routines first, and a width-64 proof of each table step, which exists only as a reverted probe. Expected after
  v0.16, not yet a milestone. (It became v0.17 when v0.16 was tagged, 2026-12-26: `ROADMAP.md`.)
- A test that mines an operator, goal 2's premise: the one vocabulary test so far needed a miner change and costs
  about 20 times the job CPU (`PARKED.md`, "Serve `lt` on top by default"), and it joins nothing to the JIT.
- The gate's own proofs as the consumer of learned laws, with no new source operator: nothing measures it, so it
  needs a spike before it can carry a check.
- A nested `rec`'s own name as a value (`PARKED.md`, "A `rec`'s self binder as a value"): goal 1 alone, on generated
  terms.
