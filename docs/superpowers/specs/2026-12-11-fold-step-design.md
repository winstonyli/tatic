---
status: done
---

# A fold step: literal operators and literal branches

## Intent and why

After βv and distribution the specialiser's terms hold operators on two literals, `(lt 0 1)`, and `if`s whose
condition is a literal. The specialiser leaves them. An `if` on a bare literal is declined by the compiler, so the
pipeline installs the source; an `if` on `(lt 0 1)` has its dead arm compiled, gated and carried; and an argument
such as `(add 3 4)` is not a value and is not inlined. Folding both, measured untrusted on top of the built
distribute step, takes gate work to 0.59 of what it is now over the 1210 census terms it changes ("Measured").
`docs/tier-cycle/`, "The fold step (2026-12-11)", has the history and what stays out
(identities, operand order, a consumer for a merged hash). This design makes the fold a certificate step, so the
pipeline may install folded terms. The set of installed terms grows two ways: a fold exposes a redex, and a fold
removes a shape the compiler declines (a comparison used as a value, a condition that is no comparison).

Decided before this spec (the session's d1, 2026-12-11): the fold is in the term, with a certificate, not in the lowering.

## Goals and anti-goals

- G1. One new certificate step, checked by `crates/tatic/src/verify/spec_check.rs`, sound in every context.
- G2. The specialiser emits it wherever it applies, in its one loop; `crates/tatic/src/jit/compile.rs` does not
  change: a folded term that does not compile falls back, and a rejected trace is the builder bug it is today.
- Anti-goals: a normaliser inside the checker; arithmetic written a second time; a term that is installed today and
  is not installed afterwards (checked by "Acceptance"'s bar that no term moves from specialised to source).

## Why the step is sound

`crates/tatic/src/lang/eval.rs#eval` runs `Prim(op, Lit x, Lit y)` as: the two literals, then the operator's value
on them, in any environment and with no effect. Where the operator has a value `v` there, the node and `Lit v` give
the same `Int` in every context. Where it has none (`div` and `mod` by zero, `div` of the least integer by -1) `eval`
fails and no step applies.

`eval` runs `If(Lit k, t, e)` as: `k`, then `t` if `k != 0`, else `e`, in the same environment. The other arm never
runs. So the node and its taken arm give the same value, error or divergence in every context.

The result is a subterm of the redex or a literal, so nothing is shifted and a closed term stays closed, and the
count of distinct nodes does not grow. An equal subterm is equal in every context, so rewriting every occurrence at
once is as sound as for the other kinds.

The folded term is typable whenever its source is. `crates/tatic/src/jit.rs` types the source and the gate proves the
installed term, its verdict sound only for a typed one, so the claim is needed as the distribute step's was. An
operator node and a literal are both `Int`. `crates/tatic/src/verify/typing.rs#infer` already types only the taken
arm of an `if` whose condition is a tree of literals and operators with a value, so on `If(Lit k, t, e)` it returns
what it returns on the taken arm. A fold can make a condition such a tree for the first time only by folding an `if`
inside it; `infer` then drops the other arm's constraints and keeps the rest, and a subset of solvable constraints is
solvable. The claim goes into `docs/proven.md` beside the distribute
step's and is pinned by a test (Testing 4).

The entry's arity: a term that installs today has an installed form of `m` leading lambdas and a source of type
`Int^m -> Int`. The folded term has that type too (an `if` types as its taken arm), so it has at most `m`, and a fold raises
the arity only of a term that does not install today (Testing 4 has one). That it still reaches `m` is not held by
construction: a fold keeps every leading lambda, but a head that gains a lambda takes one more argument, and a spine
reducible today may then not be. That loses specialisation, never meaning, and Acceptance checks it through its bar that no term moves from specialised to source.

## Measured (untrusted spike, 2026-12-11)

`docs/superpowers/spikes/2026-12-11-fold-step-spike.patch` (on `c31ae9b0`; the const and branch shapes on `8df77a9f`, which
differs in docs only) puts four step shapes behind an environment switch and replays the 1806 census terms
(`docs/runs/2026-12-11/census-fr.tsv`) through the pipeline at the production work cap, each against run
`2026-12-11-dist-pipe-after` (compared by `docs/runs/2026-12-11/scripts/fold_compare.py`):

| shape | run | Accepted (1801 before) | gate work, changed terms | longest certificate |
|---|---|---|---|---|
| one node per step (D1) | `2026-12-11-fold-spike-node` | 1805 | 0.587 (1210 terms) | 227 |
| a constant tree, or an `if` on one | `-fold-spike-const` | 1805 | 0.587 (1210) | 212 |
| bottom-up fold of the whole term | `-fold-spike-all` | 1805 | 0.587 (1210) | 205 |
| an `if` on a constant tree only | `-fold-spike-branch` | 1804 | 0.656 (1082) | 200 |

The first three install the same terms at the same work, row by row. No trace reaches `MAX_STEPS` (256) under any;
the distribute spike's rounds had 205 as their longest (the built distribute loop's, measured by Acceptance, was 206). At a 2^23 budget (run `-fold-spike-node23` against
`-dist-pipe-after23`) all 1806 stay Accepted and work is 0.566 over 1214 changed terms. Against run
`2026-12-11-dist-pipe-form`, 200 Accepted terms move from installing their source to installing specialised and none
moves back. The one term still over the production cap is a tower of `add`s on a parameter.

Three terms cost more gate work folded, the same three hashes under every shape: `0596e251ac` (1.89 times),
`31007a8141` (1.07) and `7d83c31dce` (1.01), each with fewer wasm bytes.

The whole `tatic` test suite under the first shape (run `2026-12-11-fold-spike-suite`): the differential fuzz
passes, the over-application fuzz installs 300 of 300 (296 now), and 19 tests fail, each a
pin or a fixture built on a literal the fold removes (Testing 6). The mutation test stopped at its first
assertion, so its loop has not run on a trace with fold steps.

## Decisions (and the options they beat)

**D1. The step folds one node** (decided 2026-12-11, f1). `Step::Fold { redex }`: `redex` is a
`Prim(op, Lit x, Lit y)` where the operator has a value, contracted to that literal, or an `If(Lit k, t, e)`,
contracted to its taken arm.

- Beats two kinds, one per node shape: the node's own constructor picks the rule, each rejection still has its own
  reason, and a second kind adds an arm to every match on `Step` for nothing.
- Beats a step that folds a constant tree at once, and an `if` on a constant tree (derived here from the rule
  `typing.rs#infer` already has; no surveyed design does it): 15 fewer steps on the longest certificate, for a
  memoised recursion in trusted code.
- Beats a step that has the checker fold a term bottom-up: fewest steps (205), but it is a normaliser in the trusted
  file, which `docs/superpowers/specs/2026-09-24-closure-specialisation-design.md` turned down (its option A).
- Beats a normal form the checker applies after every step: turned down by D1 of
  `docs/superpowers/specs/2026-12-11-distribute-step-design.md`, for reasons that hold here.
- Beats branches only, with no operator rule: one rule fewer, but 128 fewer terms change and the work ratio is 0.656
  against 0.587, because a folded operator is a literal and a literal argument is inlined.
- Cost: the longest census certificate is 227 of 256 steps. A trace cut at the limit is a valid
  prefix (the pipeline compiles it or falls back), so a longer one loses specialisation, not correctness.
  `MAX_STEPS` stays.

**D2. The operator's value comes from `lang::term`** (decided 2026-12-11, g1).
`PrimOp::value(self, x: i64, y: i64) -> Option<i64>` in `crates/tatic/src/lang/term.rs` is the row's value at width
64. `eval.rs#apply_prim` and `crates/tatic/src/testing/closure_trace.rs`'s operator arm become calls to it, and the
checker and the specialiser call it too.

- Beats arithmetic of the checker's own: a second table can disagree with `eval`, and a fold that disagrees with
  `eval` is unsound with nothing in the checker to notice. The file's independence is from the specialiser; `eval` is
  the meaning the step is sound against, and sharing its function makes the two agree by construction.
- Beats the checker calling `op.row().value` itself: that puts the machine's row type and the width into the trusted
  file.
- Cost: the checker now trusts the row's value function, which `eval` also runs (the gate does not; `jit/op_table_tests.rs` checks it against wasmtime and the row's circuit on samples); the independence test reads
  `use` paths and does not see it. The checker's header says so.
- Guard, in the same commit: a new `row_value_check.sh` under `scripts/check/` (with its own test) fails on
  `row().value` in a tracked `crates/` `.rs` file other than `lang/term.rs`.

**D3. `Step` becomes a kind and a redex** (decided 2026-12-11, h1). `struct Step { kind: Kind, redex: Hash }` with
`enum Kind { BetaV, Eta, Dist }`, as its own commit before the fold is added. A fourth kind is then one `Kind`
variant, one arm in `check`'s dispatch and one in the oracle's; `Step::redex`'s match and the tests' `retargeted`
go.

- Beats a fourth variant on the enum as it is: every kind carries the same one field, and each new kind adds an arm
  to `Step::redex`, `retargeted` and every pattern that only wants the redex.
- Beats a bare redex hash (decided against, s1 in `PARKED.md`, "The checker's `Step` as a bare redex hash"): the
  kind stays named in the trace. This spec writes `Step::Fold { redex }` for `Step { kind: Kind::Fold, redex }`.

## Architecture

### Checker (`crates/tatic/src/verify/spec_check.rs`, trusted)

`Step::Fold { redex }`, documented like its siblings, with its arm in `Step::redex` and in `check`'s match (the loop
is unchanged), and `fold(s, redex) -> Result<Hash, &'static str>` beside `dist`: a `Prim(op, a, b)` needs both
operands literal ("fold operands are not literals") and a value ("the operator has no value on these literals"); an
`If(c, t, e)` needs a literal condition ("fold condition is not a literal"); anything else is "redex is not an
operator or an if".

### Specialiser (`crates/tatic/src/jit/specialise.rs`, untrusted)

- `find_fold(s, t)`: the first fold redex. At each node, an `if` on a literal is returned before anything under it;
  otherwise the children are searched in order, under binders and in both arms (so a condition is folded before its
  `if` is judged); otherwise an operator on two literals with a value is returned. Each node is visited once.
- The loop of `specialise`:

  ```
  loop {
      if let Some(redex) = find_fold(cur) {
          if trace.len() == MAX_STEPS { break }
          cur = cur with redex replaced by its fold; push Step::Fold { redex }; continue
      }
      let Some(spine) = find_spine(cur) else { break };
      .. as now: distribute (an Err ends the loop) or the βv steps of the spine ..
  }
  ```

  A fold is looked for once per turn, before the spine, as distribution is (D2 of the distribute spec); the βv steps
  of one spine and the walk of one `distribute` are not interleaved with folds.

- The test oracle `replay` reads an application only inside its βv and distribute arms, and gains a `Fold` arm
  written with the specialiser's helpers.

## Testing

1. **Checker unit tests** (`spec_check/tests.rs`). Accept: each of the eight operators on two literals; an `if` on a
   nonzero literal and on zero; a fold under a binder; two occurrences rewritten in one step. Reject: `div` and `mod`
   by zero and `div` of the least integer by -1; an operand or a condition that is a variable, or an operator node
   that would itself fold; a redex that is an `App`; a redex that does not occur.
2. **Mutation test.** `retargeted` and the retarget loop's pattern take `Fold` steps, the oracle's `Fold` arm
   decides as `check` does, and the test asserts that some corpus trace holds one. Of its two `Dist` terms only
   `over_application_if_between_closures` loses its distribute steps to the fold; that assertion goes.
3. **Differential fuzz** (`crates/tatic/tests/compile_fuzz.rs#specialisation_is_checked_and_preserves_meaning_on_random_terms`).
   Unchanged in what it requires; it also asserts that some trace holds a `Fold` step. Its arity assertion holds
   because every generated body under the root's lambdas is an `Int` (a block with lambdas behind its `if` is fully
   applied).
4. **Specialiser tests** (`specialise/tests.rs`), each comparing the result by hash with a hand-built term and
   passing `check`: a condition that is an operator on two literals; an argument that becomes a literal and is then
   inlined; a dead arm holding a βv redex, with no step for it in the trace; an operator outside its domain, left;
   a fold inside a `Rec` body; a fold redex made only by a distribute step; a wrapping `add`; a taken arm that is a
   lambda under the root's lambda (the entry's arity goes from 1 to 2; the JIT's `apply` with two arguments agrees
   with `eval`). `eval` of source and result compared on
   each, and on a term whose dead arm would fail. Typing, one way: `well_typed` accepts the folded form of each
   typed source above, and of one whose dead arm is ill-typed. `kinds` prints a fold as `F`.
5. **Planted bug**, made, seen to fail a named test, and reverted: the specialiser takes the other arm of a literal
   `if` (the checker rejects the claim).
6. **Fixtures the fold empties.** Three rules, by what the test asserts. (a) A property of a shape through the
   whole pipeline (mixed arities, the curry, a callee that stays): the literal that made the shape reads a parameter
   instead; where the sample is shared with tests that need it as it is (`twice_inc_5`: `jit/ir.rs`, the demo, a
   golden), a new term in `testing/test_corpus.rs`. Where a parameter in the condition makes the dead arm count for
   typing and the source ill-typed, the literal stays and rule (b) covers the dead site. (b) One mechanism's own code on a fixed term: compiled from the source
   (`gate/tests/gate.rs#unspecialised`), as for distribution. (c) A step on a shape `specialise` can no longer reach
   (a distribute step under a constant condition, `specialise/tests.rs`'s rows for it and the typing row
   `docs/proven.md` cites): built with the walk called directly. A test that only compares values is re-pinned.
   The 19 failures of the suite run are the start: the four tests through `jit/tests.rs`'s `compiled_from_the_curry`
   (two in `jit/tests.rs`, two in `jit/compile/tests.rs`; fixtures in `testing/test_corpus.rs`) and
   `a_specialised_term_that_needs_the_curry_installs`; the mixed-arity loops of `support/samples.rs`; `twice_inc_5`
   in `gate/tests/modules.rs` (three tests) and `gate/tests/baseline.rs` (`membership_matches`, a fixture row); the
   fallback fixture of `compile/tests.rs`; `specialise/tests.rs`'s distribute rows, eval comparison and cut at
   `MAX_STEPS`; the moved lines of `gate_work_census.txt`; three `_specialised` golden WATs; the
   over-application count. A test that still passes on an emptied fixture is not in that list: the plan greps every
   user of each sample with a literal dead branch (`mixed_arity_closure_loop`, the `inconsistent_arity_*` family) and
   applies rule (a) to those too.

## Commit order

Each commit is green: (1) the replay's cell; (2) `PrimOp::value` and its two callers; (3) the fixtures of rule (a)
with their re-pins, which do not need the fold; (4) D3's split, then the fold's kind, `fold` and the checker's tests; (5) `find_fold`, the loop, the oracle's arm, the remaining tests and re-pins; (6) docs.

## Acceptance

In the first commit the pipeline census replay (`crates/tatic/src/gate/tests/replay.rs#census_replay`, with
`TATIC_REPLAY_PIPELINE` and `TATIC_REPLAY_IN` the census file) gains one cell per row, the length of the
specialiser's trace. The census is replayed on that commit and on the last, at the production cap and at 2^23
(`TATIC_REPLAY_BUDGET=8388608`): four runs through `run.ps1`, about four minutes each, the last compared with the
first commit's by `fold_compare.py`.

Expected: every term accepted before is accepted after, at both budgets; at the production cap at least 1805
Accepted and no term moving from specialised to source; gate work over the terms whose work changes at or under 0.62
of before at the production cap and 0.60 at 2^23 (spike: 0.587 and 0.566); no trace at `MAX_STEPS`. The terms that
cost more are exactly the three named above, and their cause is found and written into the finding before the work
lands. Any other is a miss; a miss is investigated and reported, not tuned away.

## Docs

- Every comment and doc that lists the trace's rules (grep "distribut").
- `docs/proven.md`: the typing claim, the fuzz counts, and its sentence on the distribute typing test's constant
  condition.
- The live descriptions of each changed sample (grep its name: doc comments in `support/samples.rs` and
  `testing/test_corpus.rs`, test comments, `docs/related-work/`, `docs/tier-cycle/`); dated measurements stay.
- `docs/TOUR.md`: a glossary entry for the fold step, "Specialisation trace" reworded; `bash scripts/check/tour_check.sh`.
- `PARKED.md`: "Folding constants and literal branches in the specialiser" is deleted when the step lands; its
  history and the acceptance runs become a finding in `docs/tier-cycle/15-the-jit-and-the-target-machine/`, indexed
  in `docs/tier-cycle/README.md`, and every cite of the entry's title (the curry's entry, the distribute finding)
  is repointed. One entry is added: a step budget that literal-dense terms outgrow (trigger: a
  trace at `MAX_STEPS`).
