# Roadmap

The project's goals, then ordered milestones, each the question it answers (format: `~/.claude/VERSIONING.md`).
`kind: experiment`: a tag marks a step and its message is the milestone sentence; tagging moves the line out of this
file. Only the user tags. Tagged so far: `v0.1.0`, `v0.2.0` (2026-10-22), `v0.3.0` (2026-10-23), `v0.4.0` (2026-10-26) `v0.5.0` (2026-10-31), `v0.6.0` (2026-10-31) `v0.7.0` (2026-11-10), `v0.8.0` (2026-11-11), `v0.9.0` (2026-11-12), `v0.10.0` (2026-11-14), `v0.11.0` (2026-11-15), `v0.12.0` (2026-11-16), `v0.13.0` (2026-11-26) and `v0.14.0` (2026-12-01; `git tag -n99`). Deferred work is in
`PARKED.md`. The cleanup break from v0.5 (`docs/superpowers/plans/2026-10-26-cleanup.md`) is done (2026-10-27).

## Goals

Every milestone serves at least one of these; work that serves none needs a stated reason.

1. **A JIT on proved equivalence.** A higher-order term runs compiled once its compiled form is kernel-proved equal to
   it on every input (`README.md`, top; the code in `crates/tatic/src/`). Wasm is the first backend, not the only
   one: the aim is to accelerate reasoning on any backend, from a provided formalization or from one found by
   exploration (an untrusted proposer, as in goal 3). How that stays inside "proof or interpreter":
   `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`.
2. **A kernel that improves itself.** It mines rewrite rules from the laws it proves, so later proofs are cheaper, and
   grows its own vocabulary through checked definitions, on the premise that a fixed vocabulary saturates (`docs/tier-cycle/`,
   "Idea" and "Risks"; the miner in `crates/church-bv/src/`). That premise now has its first measurement: on the
   fixed vocabulary, held-out M falls with distinct mined laws, and a levelling fit beats the log law at the mines'
   budget of 1000 (eight arms, extras up to 39600) and of 100 (the same arms plus one at 79200). The fitted fresh
   floor is about 45% below the base R (held-out M 6400; the shared-line floor is consistent from 2700 to 3800 at
   budget 100), and the lowest arm measured is 38% below (`docs/tier-cycle/`, "A floor, at four times the extras";
   `docs/tier-cycle/`, "The floor holds at the mines' budget of 100"). The floor has no single owner yet: its
   machine-proof part and its unprovable-`shr1` part level off alike, and the held-out check's own join budget lowers
   every arm by about 30% while the floor stays about half of R (`docs/tier-cycle/`, "What the floor is made of"; measured
   before the lagged machine, which since 2026-11-25 proves most of the `shr1` part: PARKED "A prover that knows what `shr1` means").
   One part was a seam, not the miner: the kernel spelled a not two ways, and one spelling (`xor(t, -1)`) has now
   landed, lowering held-out M by 7.5% on the gate; on that base the extras' share is unchanged (the 79200 arm 0.60 of
   R; same section). Another part is the class table's size: a table to
   size 11 lowers every band 60-74% in the check alone, and the extras keep their share under it; in serving too it
   lowers the gate's held-out M 71%, at 1.8x the job CPU (same section).
   Whether the vocabulary owns part of it is measured only on its own held-out set (`held_lt`): the bands have no `lt`. `lt` as a word pays on its own
   laws (`docs/tier-cycle/`, "`lt` as a word pays on its own laws, counted only"), and its miner half is on main, off by default (`LT_ON_TOP`): at 5828 extras a mine it cuts `held_lt` M 91% for no control
   cost, at main's 319 only 28% for +0.9%, or 90.6% with `LT_EXTRAS_N=728` at 26x the work (`PARKED.md`, "Serve `lt` on top by default").
3. **The KR&R tier of a cycle with a GPU model.** A learned model on the GPU tier (nothing
   built; the idea came from the tiered-AI direction of the inactive scratchtape repo, which this repo does not rely on) proposes what to explore; the kernel checks and proves it, and returns rules and signals.
   The model's output is untrusted (`docs/tier-cycle/`, "Idea").
   **Held (2026-11-07):** no claim source in reach has a label costly or uncertain enough for a model to save work (`docs/tier-cycle/`, "No claim source with room for a model"); trigger: a claim source whose labels cost far more than a model's prediction. The calibrated belief layer designed for between model and kernel was deleted (2026-11-14, aed1363; restore with `git revert aed1363`; `PARKED.md`, "Belief layer stage 2").

Goals 1 and 2 meet in compiled hot transformations with learned compilations. That is not a milestone yet: the mined
rules find no work in the JIT's programs (`PARKED.md`, "Compile hot transformations", with its trigger; results in
`docs/tier-cycle/`, "Other ways to join the JIT and the loop").

## Milestones

v0.6 (`git tag -n99 v0.6.0`; findings in `docs/tier-cycle/`, "A learned scorer over the extras", "Q2 primary run" and "Selecting the extras by straggler verdict") closed with selection by `small` as the answer; what it left is in `PARKED.md`. Goal 3 is held (above), so the next
milestone serves goal 1 or 2.

v0.7 (`git tag -n99 v0.7.0`; goal 1) closed with the straight-line fragment's install gated on a kernel proof of the
emitted instruction list itself, where v0.6 proved a model of the compiler. What showed it: `jit.rs#prove_install`
sends the five fragment terms to `proof/gate.rs#gate` alone (`jit/tests.rs`: `fragment_terms_install`,
`the_gates_verdict_is_final_for_fragment_terms`), and seven mutations are rejected
(`proof/tests/gate.rs#gate_rejects_mutations`). Its decisions are in the spec
(`docs/superpowers/specs/2026-11-08-v07-straight-line-gate-design.md`); findings in `docs/tier-cycle/`, "v0.7's first
steps: the census and the emit spike" and "The gate's costs, and the rules they triggered".

v0.8 (`git tag -n99 v0.8.0`; goal 1) closed with loops, self-calls and module callees installing from the emitted
code through one generated simulation proof, on an instruction table with locals as a frame passed in. What showed it:
the workspace suite on main after the merge (806 passed, 0 failed), the Goal 1 and 2 verdict columns in
`proof/tests/baseline.rs#VERDICTS`, mutants in `proof/tests/{gate_mutants,modules}.rs`, `held_out_terms_are_accepted`
and `toy_table.rs` (the toy's "installs" read as the gate's verdict, confirmed at tag). Its decisions are in
`docs/decisions/2026-11-10-v08-shape-and-any-backend.md` and the spec
(`docs/superpowers/specs/2026-11-10-v08-recursion-once-design.md`); findings in `docs/tier-cycle/`, "v0.8's build:
measurements and checks" and "v0.8's modules: measurements".

v0.9 (`git tag -n99 v0.9.0`; goal 1) closed with a self-tail-recursive function installing as a wasm loop whose text
the kernel proved, at the v0.7 loop's speed. What showed it: `proof/tests/loop_form.rs#the_shipped_loops_install_in_loop_form`
(`capturing_closure_loop` and `held_out_b` gate `Accepted` with `br $top` and no self `return_call`), the 54 mutants in
the same file, and the timed bench run `pfl-bench-b1` (closure loop warm 4.416 us against v0.7's 4.4 us and main's
25.6 to 27.2 us). Spec and plan: `docs/superpowers/specs/2026-11-12-proved-loop-form-design.md`,
`docs/superpowers/plans/2026-11-12-proved-loop-form.md`; findings in `docs/tier-cycle/`, "The proved loop form:
measurements".

v0.10 (`git tag -n99 v0.10.0`; goal 1) closed with closures and partial operators installing from emitted code the
kernel proved: closure values and `call_indirect` dispatch over the table, and `%` guarded by its domain, take the
census from 17 to 27 rows `Accepted` with none `Rejected`. What showed it: `proof/tests/baseline.rs#VERDICTS` (27
`Accepted`, 13 `NotCovered`), the closure-convention mutants in `proof/tests/gate_mutants.rs`,
`a_closure_call_at_another_arity_is_not_covered` in `proof/tests/gate.rs`, and the suite run
`2026-11-14-final-fix-suite` (exit 0). Three of the eight closure rows have an empty dynamic set, so their `Accepted`
says only that each closure call traps on both sides. Along the way one instantiation memo cut the kernel's check work
(counts, untimed). Specs and plans: `docs/superpowers/specs/2026-11-13-partial-row-and-gcd-design.md`,
`docs/superpowers/specs/2026-11-13-closures-through-the-gate-design.md` and their plans; findings in `docs/tier-cycle/`,
"The proved loop form: measurements" (the memo), "The partial row and gcd through the gate" and "Closures through the
gate".

v0.11 (`git tag -n99 v0.11.0`; goal 1) closed with nested closure calls installing through the gate: a module whose
closure values all take one argument builds a k-argument call as k one-argument calls, stays off curried dispatch, and the
four `inconsistent_arity_*` rows go from `NotCovered` to `Accepted`. What showed it: `proof/tests/baseline.rs#VERDICTS`
(31 `Accepted`, 9 `NotCovered`, none `Rejected`), `unary_live_sites_install_with_a_proof` in `proof/tests/gate.rs`, and
the suite run `2026-11-15-bump-0.11-suite`. Along the way a kernel work cap replaced the source cost, two caches made the
gate's work linear in a body's dispatches, and building the statement under the probe cut the census's gate work from
1460 k to 897 k (counts, untimed). The goldens `crates/tatic/tests/golden/gate_work_census.txt` and `gate_work_shape.txt`
now hold those counts in the suite, and `the_probe_built_statement_is_the_inline_one` checks that the proof's inferred
type is the statement. Findings in `docs/tier-cycle/`, "Unary closure calls nested".

v0.12 (`git tag -n99 v0.12.0`; goal 1) closed with capturing closures installing through the gate: a record's env words
are its leading frame slots (`EnvAccess` `Direct` or `Pointer`, its `width` checked by `width_check`), a closure call
lowers its head once into a scratch slot, and allocation, loads and stores are table rows over an abstract memory
`Mem al nx ld st` that the source reading mirrors record for record; a direct call into a `Pointer` record reads its
packed record word as a leading argument (y2). `oversized_source_with_a_shrinking_step` and both `over_application`
rows go from `NotCovered` to `Accepted`. What showed it: `proof/tests/baseline.rs#VERDICTS` (34 `Accepted`, 6
`NotCovered`, none `Rejected`), `a_capturing_combinator_called_directly_and_as_a_value_is_accepted` in
`proof/tests/capturing.rs`, and the suite run `2026-11-16-bump-0.12-suite`. The rows' gate work: `oversized` 28,922,
`over_application_if_between_closures` 60,824 and `_of_params` 64,247 (0.014, 0.029 and 0.031 of the cap; counts,
untimed). The decisions (d1 to y3, O1 to O3) are in the spec,
`docs/superpowers/specs/2026-11-15-capturing-closures-through-the-gate-design.md`; findings in `docs/tier-cycle/`, "Env
words as leading frame slots" and "The abstract memory under the work cap: a spike". A `rec` closure value stayed out;
`parse` reads it since decision q1 (2026-11-16, `proof/tests/capturing.rs#a_let_bound_rec_closure_value_is_accepted`).

v0.13 (`git tag -n99 v0.13.0`; goals 1 and 2) closed with partial applications, non-tail `If`s, `rec` closure
values and curried rows installing through the gate, taking the census from 34 to 39 rows `Accepted` with none
`Rejected`, and with the mined-law check proving `shr1` laws through a lagged machine (held-out NOT PROVED 80 to 6 at
band 11; `docs/tier-cycle/`, "What the floor is made of"). What showed it: `proof/tests/baseline.rs#VERDICTS` (39
`Accepted`, 1 `NotCovered`, none `Rejected`) and the suite run `2026-11-26-bump-0.13-suite`. Its steps, in order:

`parse` reads a `rec` closure value like a lambda's (decision q1, 2026-11-16). Then it reads an `If` in any position (s1, 2026-11-16; `docs/tier-cycle/`, "A non-tail If in the source
reading: a spike"): `calls_a_capturing_closure_picked_by_if` is `Accepted`, and `VERDICTS` reads 35 / 5 / 0. Then
the curried rows read as unary (s2, 2026-11-18; `docs/tier-cycle/`, "The curried rows read as unary (s2, 2026-11-18)"):
a declined term is curried in the source, its reverse trace checked, curried dispatch is deleted, both
`inconsistent_arity_*_instance` rows are `Accepted`, and `VERDICTS` reads 37 / 3 / 0.

Then partial applications as closures (s3, 2026-11-19;
`docs/tier-cycle/`, "Partial applications as closures (s3, 2026-11-19)"): `curry` expands every under-application of a `rec` into an exact call, a new `Step::Eta` in the certificate
checker proves the rewrite, the partial-application wrapper and its prover arm are deleted, an over-application is typed
by the arrows its result has left, and both `a_pap_of_a_*` rows are `Accepted`, so `VERDICTS` reads 39 / 1 / 0 (the
one left, `open_redex_probe`, has a free variable by design). The spec is
`docs/superpowers/specs/2026-11-18-partial-applications-as-closures-design.md`. On goal 2 in the same span: `lt` is
a word in the kernel (2026-11-22), not has one spelling (2026-11-24), and `shr1` is a one-step lag in the machine
(2026-11-25), whose proofs m1 and l3/x2 made 17.9% and 5.5% cheaper in retired instructions (same section); where
that leaves the goals: `docs/tier-cycle/`, "Status against the goals and the vision (2026-11-26)".

v0.14 (`git tag -n99 v0.14.0`; goal 2) closed with the mined-law check proving all 250 laws of its held-out check
(246 at the old carry cap), with church-bv's lemmas as checked theorem entries of one table rather than `Free`
parameters, and with the miner's scorings joining at a visit cap of 50. What showed it: the decisions in
`docs/decisions/2026-11-30-a-more-novel-kernel.md` ("Adopted: the lemma table (w1, 2026-11-30)", "A leaf budget for
the carry cap (j2, 2026-11-30)") and the suite run `2026-12-01-bump-0.14-suite`. The kernel also lost W, Sup and
WRec (r2).

- v0.15 **Prefix core text** - source text is one prefix spelling of the core term, read by the exact inverse of its printer; the infix grammar and its six sugars are gone.

Other candidates are in `PARKED.md`.
