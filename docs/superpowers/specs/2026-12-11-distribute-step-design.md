---
status: active
---

# A distribute step: arguments into the arms of an `if`-headed call

## Intent and why

The specialiser's inlining leaves calls whose head is an `if`, `((if c f g) a)`. The fragment does not read that shape
(`Shape::OtherCall` in `crates/tatic/src/jit/shape.rs`), so the specialised term is declined and the pipeline installs
the source, on nearly every census term the specialiser changes (`PARKED.md`, "Calls headed by an `if`", has the
counts). `(if c (f a) (g a))` is the same program, and its arms are then calls the specialiser already contracts.
Measured untrusted (y2, same entry), the rewrite cuts gate work to about a quarter. This design makes it a certificate
step, so the pipeline may install those terms.

Decided before this spec (v1, 2026-12-10): the mechanism is a third `Step` kind and the specialiser emitting it, not a
further call shape in the fragment's readers.

## Goals and anti-goals

- G1. One new certificate step, checked by `crates/tatic/src/verify/spec_check.rs`, sound in every context with no
  side condition.
- G2. The specialiser emits it for every `if`-headed call, until a limit stops its loop; the pipeline's code does not
  change.
- Anti-goals: a normaliser inside the checker, or the checker reading anything beyond `lang::term`; a step with a side
  condition; a term that is installed today and is not installed afterwards (checked per term by "Acceptance", not
  held by construction: see "Pipeline").

Not in this work: folding constants and literal branches (`PARKED.md`; z3 re-measured it on top of this step) and the
curry's decline (parked by w1).

## Why the step is sound

`crates/tatic/src/lang/eval.rs#eval` runs `App(If(c, t, e), a)` as: `c` (a `TypeError` unless it is an `Int`), the
chosen arm, `a`, the application. It runs `If(c, App(t, a), App(e, a))` as: `c` (the same `TypeError`), then the
chosen `App`, which is the arm, `a`, the application. The same subterms run in the same order in the same environment,
`a` exactly once and only after `c` and the arm, so the two terms give the same value, error or divergence in every
context. No binder is crossed, so nothing is shifted and a closed term stays closed. An equal subterm is equal in every
context, so rewriting every occurrence at once is as sound as for βv.

The distributed term is typable whenever its source is, which installation needs: `crates/tatic/src/jit.rs` types the
source and installs an equivalent term. If `If(c, t, e)` has type `A -> B` and `a` has `A`, both new arms have `B`;
any solution of the source's constraints in `crates/tatic/src/verify/typing.rs#infer` extends to the distributed
term's, since the two copies of `a` put the same constraints on what they share with their context; and where it
types only the taken arm of a constant condition, `c` is unchanged, so the same arm is taken. The converse does not hold and is not needed. This is a new claim of this work: it is written
into `docs/proven.md` beside "A curried term is typable whenever its base is" and pinned by a test (Testing 4).

## Decisions (and the options they beat)

**D1. The step contracts one `if` under one argument** (recommended; the user's call).
`Step::Dist { redex }`, `redex` an `App(If(c, t, e), a)`, contracts to `If(c, App(t, a), App(e, a))`.

- Beats a step that takes a whole spine through every nested `if` of its head: it trades some untrusted bookkeeping
  in the specialiser for a recursion with a stop rule in trusted code, and the step budget does not need it. In the
  spike's rounds (run `2026-12-11-z3-dist-steps2`) the longest census certificate is 205 steps with one step per `if`
  and 194 with one per spine, against `MAX_STEPS` 256.
- Beats a normal form the checker applies itself after every step (no step in the trace, so no step budget): it puts a
  rewriting pass in the trusted file, changes what `check` means from "this trace replays" to "replays up to a normal
  form", and makes the rewrite unconditional for every caller of `check`, the curry's reverse check included.

**D2. The specialiser distributes in its one loop** (recommended; the user's call). `find_spine` also returns a
maximal spine whose head is an `if`, whatever its arms (a call that is declined today has nothing to lose); the loop
pushes each of its arguments, in order, through the head's `if`s, then goes on. The arms are then ordinary spines the
same search finds.

- Beats a second pass run in rounds with `specialise` (the spike's shape): a round loop with its own cap and two
  traces to join, for the same fixpoint.
- Beats distributing only where a βv contraction has just left arguments on an `if` (derived here from where the shape
  is made; no surveyed design does it): no change to the search, but a call headed by an `if` in the source stays
  declined, which the one-loop rule covers with no more code.

## Architecture

### Checker (`crates/tatic/src/verify/spec_check.rs`, trusted)

- `Step::Dist { redex }`, documented like its siblings. `dist(s, redex)`: `redex` must resolve to `App(f, a)` ("redex
  is not an application") with `f` an `If(c, t, e)` ("redex head is not an if"); the result is
  `If(c, App(t, a), App(e, a))`.
- Split before the add, as its own commit with no behaviour change (after Acceptance's first commit): the βv arm of `check`'s loop moves into
  `beta_v(s, redex) -> Result<Hash, &'static str>` beside `eta`, and `Step::redex(self) -> Hash` replaces the
  or-pattern that names every kind (`check`, `crates/tatic/src/gate/tests/baseline.rs`). The loop is then: occurs,
  contract by kind, replace every occurrence, count nodes.
- The header's "Why βv and η, and nothing more" becomes three rules, with the argument above in its own words.

### Specialiser (`crates/tatic/src/jit/specialise.rs`, untrusted)

- `find_spine` takes a maximal spine (not in function position) that `reducible` accepts, as now, or whose head is an
  `If`. Its order stays innermost first.
- An `if`-headed spine `App^n(If .., a1 .. an)` is distributed argument by argument. For argument `ai` the walk
  starts at `T = App(head, ai)`. The next redex is the first node, in pre-order from `T` and descending only through
  `if` arms, that is an `App(F, ai)` with `F` an `if`. The loop contracts it, applies that replacement to the whole
  term, to `T` and to the remaining arguments, and looks again from the new `T`; with none left, `T` is the head for
  the next argument. The redex is always read off the current `T`, never off a list made earlier, because a step
  rewrites every occurrence of its redex anywhere (a head `If(c, J, J)` with `J` an `if` takes one step for both
  arms). All `n` arguments go before the loop searches again, so `reducible` judges each arm as a spine with all its
  arguments; an `if`-headed call the walk leaves is found by the next search.
- The limits stop the loop as for βv. A trace cut in the middle of a spine is a valid prefix; the term still holds an
  `if`-headed call, is declined, and the pipeline falls back.
- The test oracle `replay` (`#[cfg(test)]`, the mutation test's independent replay) gains a `Dist` arm written with
  the specialiser's own helpers, and its `contains` a seen-set (shared arms make the bare walk exponential).

### Pipeline (`crates/tatic/src/jit/compile.rs`)

`compile_candidate` and `Shape::OtherCall`'s decline sites (`build_node`, `gate/reach.rs`, the gate parser's
wildcard) are unchanged. The fallback to the source covers a specialised term that does not compile or whose trace is
rejected; it does not cover one that compiles and then fails the gate, since `jit.rs#prove_install` does not retry
the source. Far more terms now install specialised, so "nothing installed today is lost" rests on Acceptance.

### Cost

The argument is one shared node in the term but is emitted once per arm. The bounds are the existing ones:
`MAX_NODES` in the checker, `MAX_TREE_NODES` in `try_compile`, then the fallback.

## Testing

1. **Checker unit tests** (`spec_check/tests.rs`). Accept: the exact shape with a value argument, with a non-value
   argument (a call, a division that fails), under a binder, and with two occurrences rewritten in one step. Reject:
   a redex that is not an application; a head that is an `Abs`, a `Var` or a `Prim`; a redex that does not occur; a
   correct replay whose claim has the arms swapped, the argument missing from one arm, or the argument applied to the
   condition.
2. **Mutation test.** `every_mutated_certificate_is_rejected_unless_it_really_replays_to_its_claim` then meets `Dist`
   steps in the traces of the corpus's `over_application_if_between_closures` and
   `tail_recursive_loop_with_if_between_closures_self_call_arg`; its retarget mutation also retargets `Dist` steps,
   keeping the kind.
3. **Differential fuzz** (`crates/tatic/tests/compile_fuzz.rs#specialisation_is_checked_and_preserves_meaning_on_random_terms`).
   Unchanged in what it requires; it also asserts that some of its traces hold a `Dist` step.
4. **Specialiser tests** (`specialise/tests.rs`), each comparing the result by hash with a hand-built term and passing
   `check`: `(\x. if x f g) v a`, where the head is an `if` only after a βv step; a head of nested `if`s; a head
   `If(c, J, J)` sharing an inner `if`; two arguments; a call with variable arms; and, on the walk called directly (the innermost-first search contracts
   these before the outer spine), a second argument holding the first's redex and an arm holding an equal copy of an
   earlier redex; an `if`-headed call inside a `Rec` body; a trace cut at `MAX_STEPS` in the middle of a
   spine (enough βv redexes ahead of a two-argument `if`-headed call). And typing, one way only:
   `well_typed` accepts the distributed form of each typed source above, and of one whose constant condition leaves
   an ill-typed arm dead.
5. **Planted bug**, made, seen to fail a named test, and reverted: the specialiser emits an inner `if`'s step before
   its outer one (the checker rejects the trace and `BuilderBug::BadTrace` counts it).
6. **Fallback.** `compile/tests.rs#a_checked_specialisation_that_does_not_compile_falls_back_to_h` loses its fixture
   (its term now compiles specialised). Its new fixture is a term whose source stays within `MAX_TREE_NODES` and
   whose distributed form, and its curry, exceed it: the same over-application of a closure that returns one of two
   lambdas, its last argument a non-value that is large as a tree (over half the cap) and small as a DAG.
7. **Expected to move:** the rows of the three if-between-closures terms (the two of Testing 2 and
   `over_application_if_between_closures_of_params`) in `gate/tests/baseline.rs` and
   `crates/tatic/tests/golden/gate_work_census.txt`, and any `_specialised` golden or `stats.specialised` count whose
   term held an `if`-headed call. The subjects of `gate/tests/gate_mutants.rs` that pin closure code on those terms
   compile from the source (`try_compile`), since the specialised terms no longer carry closures.

## Acceptance

In the first commit, before any other change, `crates/tatic/src/gate/tests/replay.rs#census_replay` gains the
pipeline switch the spike carries (`TATIC_REPLAY_PIPELINE`: compile through `compile_specialised` and gate against
the term it installs), and the census input is added to the repo under a dated folder of docs/runs: the rows of
`tests.tsv` of run `2026-12-03-gatecov-census-fr`, first row of each of its 1806 distinct hashes, in file order. That
input is replayed through the pipeline on that commit and on the last one, at the production work cap and at 2^23:
four runs through `run.ps1`, each writing `%RUN_DIR%\replay.tsv` (about half an hour each, from y2's 1154 rows in 9
to 14 minutes), compared row by row with `docs/runs/2026-12-10/scripts/r1_compare.py` and, at 2^23, `r1_cap.py`. The
replay is the gate's verdict, not installation: typing rests on Testing 3 and 4.

Expected, at both budgets, against the pipeline on the first commit: every term accepted before is accepted after,
and no term costs more gate work. At 2^23,
from y2 (which covered the 1154 terms the rewrite changes): over the terms whose work changes, total gate work at or
under 0.30 of before (y2: 0.264; the loop's order differs from the spike's rounds), and of the terms over the 2^21 cap
before, at least 170 come under it (y2: 178 of 182). A miss is investigated and reported before anything lands, not
tuned away.

## Docs

- Every comment and doc that names the trace's rules as βv and η (grep both spellings; `README.md` and `jit.rs`'s
  typing comment among them), and `shape.rs`'s `OtherCall` comment.
- `docs/proven.md`: the typing claim above, and the fuzz counts it pins, which move.
- `docs/TOUR.md`: a glossary entry for the distribute step; "Eta step" and "Specialisation trace" reworded; step 5 of
  the flow; `bash scripts/check/tour_check.sh`.
- `PARKED.md`: "Calls headed by an `if`" is deleted when the step lands; its numbers and the acceptance run become a
  finding in `docs/tier-cycle/15-the-jit-and-the-target-machine/` (indexed in `docs/tier-cycle/README.md`), which the
  folding and curry entries then cite. Two entries are added, each with its trigger: a duplication policy (a term
  the tree cap declines only after distribution) and `reducible` seeing through `if` arms
  (`(\x. if c (\y. A) (\y. B)) v a` with a capturing `v` used in `A` is not inlined). A third, retrying the source
  when the specialised term fails the gate, only if Acceptance finds a term lost.
