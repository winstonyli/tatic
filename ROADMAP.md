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
on that workload, in tests only; v0.18 below deletes that step, which fired on 13 of 1,075 compositions of the
workload, and has the specialiser substitute an operator argument used once and first, which needs no law.

## Milestones

Finished milestones are the tag messages (`git tag -n99`). What showed each of v0.6 to v0.14 was met, with its specs
and findings, is in this file's history: `git show 62cdcc4:ROADMAP.md`. Goal 3 is held (above), so the next milestone
serves goal 1 or 2.

- v0.18 **Step goes, first uses substituted** - The class table step and what only it used are deleted, and the
  specialiser writes an operator argument in place of the parameter that binds it where that parameter is used once and
  reached first, a step the checker accepts in every context, decided by a workload of compositions of the 25 Hacker's Delight routines of
  `docs/corpora/hd-own/cases.txt`.
    - Done when: the step and what only it uses are deleted, each of the 275 compositions whose parameter is used
      once compiles to one function and installs on the gate's `Accepted`, and the finding says why.
    - Met 2026-12-28, not tagged: the 275 are one function each (4,247 to 3,347 module instructions), and all 1,075
      compositions install and answer as `eval` (`docs/tier-cycle/`, "An operator argument used once and first is
      substituted, and the table step is deleted (2026-12-28)").
    - The milestone was first named "Step ships or goes" (ship the step with a laws crate, or delete it, by a count
      of the compositions an accepted law fires on); the count and the decision are the two bullets below.
    - Chosen 2026-12-28, when v0.17 was tagged, over three candidates left from 2026-12-26 (a test that mines an
      operator, the gate's own proofs as the consumer of learned laws, a nested `rec`'s own name as a value:
      `docs/tier-cycle/`, "Status against the goals and the vision (2026-12-26)", "The milestone after v0.15"). v0.17
      left the step in tests only, and this milestone puts to a count the trigger of its parked entry (`PARKED.md`, "A shared
      laws crate, and the table step outside tests"); what v0.17 measured: `docs/tier-cycle/`, "The class table step
      (2026-12-27)".
    - Counted 2026-12-28, by a probe in tests: 13 of 1,075 compositions with the engine as it is, all one degenerate
      shape, because the specialiser keeps an operator argument bound by a `let` the step does not see through; 368
      with the argument substituted (`docs/tier-cycle/`, "The table step on compositions of the routines
      (2026-12-28)"). The 368 rest on laws mined from the same compositions: laws mined on other compositions keep 4%
      to 27% of the fall, and substituting an operator argument needs the checker's value rule changed
      (`docs/tier-cycle/`, "What the table step adds on compositions, apart from substitution (2026-12-28)"). Decided
      2026-12-28: delete the step and substitute an operator argument used once and first.