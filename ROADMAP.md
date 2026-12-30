# Roadmap

The project's goals, then ordered milestones, each the question it answers (format: `~/.claude/VERSIONING.md`).
`kind: experiment`: a tag marks a step and its message is the milestone sentence; tagging moves the line out of this
file (`git tag -n99` lists the tags with their dates and sentences). Only the user tags. Deferred work is in
`PARKED.md`.

## Goals

Every milestone serves at least one of these; work that serves none needs a stated reason.

1. **A JIT on proved equivalence.** A higher-order term runs compiled once its compiled form is kernel-proved equal to
   it on every input (`README.md`, top; the code in `crates/tatic/src/`). Wasm is the first backend, not the only
   one: the aim is to accelerate reasoning on any backend, from a provided formalization or from one found by
   exploration (an untrusted proposer, as in goal 3). How that stays inside "proof or interpreter":
   `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`.
2. **A kernel that improves itself.** It mines rewrite rules from the laws it proves, so later proofs are cheaper, and
   grows its own vocabulary through checked definitions, on the premise that a fixed vocabulary saturates (`docs/tier-cycle/`,
   "Idea" and "Risks"; the miner in `crates/church-bv/src/`). The premise is measured on the fixed vocabulary:
   held-out M falls with distinct mined laws and levels off at a floor (`docs/tier-cycle/`, "A floor, at four times
   the extras"; `docs/tier-cycle/`, "The floor holds at the mines' budget of 100"). What the floor is made of, and the
   two seams that lowered it (one spelling of not, the class table's size): `docs/tier-cycle/`, "What the floor is made
   of". The vocabulary's share is measured only on its own held-out set, `held_lt`: `lt` as a word pays on its own laws
   (`docs/tier-cycle/`, "`lt` as a word pays on its own laws, counted only"), and its miner half is on main, off by
   default (`PARKED.md`, "Serve `lt` on top by default").
3. **The KR&R tier of a cycle with a GPU model.** A learned model on the GPU tier (nothing
   built; the idea came from the tiered-AI direction of the inactive scratchtape repo, which this repo does not rely on) proposes what to explore; the kernel checks and proves it, and returns rules and signals.
   The model's output is untrusted (`docs/tier-cycle/`, "Idea").
   **Held (2026-11-07):** no claim source in reach has a label costly or uncertain enough for a model to save work (`docs/tier-cycle/`, "No claim source with room for a model"); trigger: a claim source whose labels cost far more than a model's prediction. The calibrated belief layer designed for between model and kernel was deleted (2026-11-14, aed1363; restore with `git revert aed1363`; `PARKED.md`, "Belief layer stage 2").

Goals 1 and 2 meet in compiled hot transformations with learned compilations. That is not a milestone yet: the mined
rules find no work in the JIT's programs (`PARKED.md`, "Compile hot transformations", with its trigger; results in
`docs/tier-cycle/`, "Other ways to join the JIT and the loop"). v0.16 was the first half of that trigger (the
operators and a named workload); v0.17 put the one learned part that measured a gain, the class table, to work
on that workload, in tests only; v0.18 deleted that step, which fired on 13 of 1,075 compositions of the
workload, and has the specialiser substitute an operator argument used once and first, which needs no law.

## Milestones

Finished milestones are the tag messages (`git tag -n99`). What showed each of v0.6 to v0.14 was met, with its specs
and findings, is in this file's history: `git show 62cdcc4:ROADMAP.md`. Goal 3 is held (above), so the next milestone
serves goal 1 or 2.

- v0.20 **A let as a frame slot** - A `let` whose value is a word compiles to one frame slot, written once and read
  at each use, with the gate proving that code against the source term, so a composition whose operator argument is
  used twice or more is one function where it is two today.
    - Done when: of the 1,075 compositions, the 800 that keep a callee today (275 are one function: run
      `2026-12-29-c2-close-compositions` in `docs/runs.md`) are one function each, and all 1,075 install on the gate's
      `Accepted` and answer as `eval`. Functions and instructions are counted; no time is claimed without a timed run.
    - Chosen 2026-12-30, when v0.19 was tagged, after a survey of the five candidates v0.19 was chosen over: it is
      the only one with a count on the named workload (`PARKED.md`, "A `let` as a frame slot"). The others have none
      today: substituting where the first-use rule refuses moves 0 of the 1,075 (the 800 are refused for size, not
      by that rule); the workload has no `rec`; no gate step takes a law; a mined operator moves no composition.
      A probe the same day showed the machine prover accepts a held slot against a source that binds the word
      once; the gate's reading, the lowering and the specialiser's rule are open (same entry).
