## Status against the goals and the vision (2026-11-26)

A read-only survey at main 62cc876 (v0.12.0 plus 132 commits): five readers, each checked by a second reader against
the files and git (workflow `wf_2a961d87-781`; 25 corrections, mostly dates and counts). Verdicts here; the facts behind
them stay in the sections cited.

### Where the effort went
- **Goal 1** (`ROADMAP.md`, "Goals") closed fragments through v0.12 and then s1-s3 (2026-11-16 to 11-19): the census
  went from 34 to 39 rows `Accepted`, 1 `NotCovered`, 0 `Rejected` (`ROADMAP.md`, after v0.12). No goal 1 feature has
  landed since 2026-11-19.
- **Goal 2** took nearly all the work from 2026-11-20 on: `lt` as a word in the kernel, the floor's parts, one
  spelling of not, the lagged machine, and the speed of its proofs (m1, l3, x2; "What the floor is made of"). The
  learned side has not grown since 2026-11-14: the rule set and the class table's representatives are still the
  whole of it (`docs/learned-vs-fixed.md`). Vocabulary growth, the premise goal 2 names, is untested ("The floor has
  no single owner yet" in `ROADMAP.md`, goal 2).
- **Goal 3** is held since 2026-11-07 and no model has been built ("No claim source with room for a model"). Its
  trigger is further away than it was: the lagged machine made labels cheaper, and every label in reach costs
  milliseconds. The one claim source rated costly and uncertain is vocabulary growth, which waits on goal 2.

### Against the repo's own concept
The first substantive commit (f040e28, 2026-09-18) and `README.md` describe a JIT that installs a compiled form once
it is proved equal on a formalized target machine; that held through v0.12, narrowed to the compiled fragment of
`docs/types.md` (deleted in the commit `docs: one prover; types.md folded into proven.md`; before it: `git show d7e0540:docs/types.md`) (first-order Int arithmetic with self-recursion and closures) over wasm. The mined rules still find no
work in the JIT's programs (`PARKED.md`, "Compile hot transformations, with learned compilations (lowering rules mined
by target cost)", rechecked 2026-11-19), so the goal 2 gains since 2026-11-20 (held-out misses, retired instructions)
are measured on church-bv's own law corpus and have no consumer in goal 1. Reading (an inference, not measured): the
last rounds of instruction-count work on `tree_proof` (now 9.2% of a sweep) are a local optimum of that benchmark.

### Against the long-term vision
The user's statement of the vision (2026-11): no builtins, not even naturals; each term a sequent whose antecedents
hold its inputs, resources and assumptions about the environment (axiomatic types, maps from its operations to
instruction sequences on a target machine that is itself a term); compilations learned and cached; computation,
compilation and verification one process.

| Point | In the repo |
|---|---|
| No builtins | contradicted in the source language (`lang/term.rs#PrimOp`: eight Int operators, wasm the only target); partial in the kernel (five primitives, Bool and Nat defined) |
| Terms as sequents over resources and environment | absent; surveyed and decided against a sequent core 2026-11-30 (`docs/decisions/2026-11-30-a-more-novel-kernel.md`), and its paper check done 2026-12-06 (`docs/decisions/2026-12-06-sequent-paper-check.md`: graded closed, equational weakly open) |
| The target machine as a term | partial: the `Ins` row table is the backend's formalization, a Rust table, not a kernel term (`docs/decisions/2026-11-10-v08-shape-and-any-backend.md`) |
| Maps from operations to instruction sequences | partial: a proof per program by the gate, not a map between theories |
| Learned, cached compilations | weak: proved forms are cached by hash; learned compilations are parked (entry above) |
| Computation = compilation = verification | partial: one kernel, but separate pipelines (specialise, gate, miner) |

The largest gap is the premise (builtin Int operators and a fixed target), not the miner.

### What would move it
Ranked candidates, each with its own entry: the vocabulary test (`PARKED.md`, "Serve `lt` on top by default"; then titled "`lt` as a word in the miner (lt-word's miner half)"), run as floor arms on the `held_lt` band; run the same day, it failed on its control:
`docs/tier-cycle/`, "`lt` as a word in the miner on main's base: `held_lt` M falls, the control rises (c1,
2026-11-26)"); the JIT's `PrimOp` gaining the loop's bitwise
operators and shifts, the first half of the hot-transformations trigger (a shift spiked the same day: `docs/tier-cycle/`, "A shift in the source language, a spike (h3, 2026-11-26)"); the proved tail call (`PARKED.md`, its
trigger met 2026-11-16); a design note for the sequent formulation (since written as a decision: `docs/decisions/2026-11-30-a-more-novel-kernel.md`).
