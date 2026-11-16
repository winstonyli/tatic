### A rec's self as a value, and a PAP as a value: two spikes (2026-11-16)

Two throwaway spikes on `114a42e` (v0.12.0 plus two commits). Neither change is kept. The patches apply to that commit:
`docs/superpowers/spikes/2026-11-16-n1-unfold-rec-spike.patch` and `docs/superpowers/spikes/2026-11-16-n2-pap-value-spike.patch`.

**n1: can a term rewrite stand in for the self binder as a value?** The question: a nested `rec` whose body uses its self
binder other than as a saturated call (passed as an argument, under- or over-applied, captured by an inner lambda) is
declined by the compiler (`jit/compile.rs#build_read`: the self binder is below `capture_base`). Would unfolding each
such occurrence into a copy of the `rec` literal make it compile, so that the self binder never needs to be a
first-class value? Method: a rewrite pass and five well-typed terms, one per shape, plus a saturated control (runs
`2026-11-16-spike-n1-f`, `-h`, `-i`).

- No. All five terms decline before the rewrite and after each of three rounds. Each round rewrites exactly one
  occurrence and never reaches zero, and the tree grows linearly (for example 45, 64, 83 nodes). `eval` of the
  rewritten term equals `eval` of the source on 4 inputs per round.
- The reason is structural: the copy that replaces the self binder is the `rec` literal, and its body holds the same
  non-call occurrence. The fixpoint `L = rec body[f := L]` is an infinite term, and hash-consing does not close it,
  since each rewritten `rec` hashes differently from the copy inside it. A `rec` with no non-call occurrence already
  compiles, so the rewrite can only run out of fuel.
- Folding the rewrite into the specialiser would also cost a certificate: `try_compile` checks the decompiled module
  against the term it is handed, so the step would need its own independent check in `verify/spec_check.rs`, which
  today states that a `Rec` is never unfolded.
- A top-level `rec` with a non-call self declines whatever is done to its body, since the entry has no table slot.
- One shape is already covered: a self binder passed to a literal lambda compiles through `compile_specialised`,
  because the specialiser's βv step turns `(\h. h (m-1)) f` into `f (m-1)`.
- Side measurement (run `-i`): with the guard in `proof/gate.rs#parse` widened from
  `Shape::Combinator { is_rec: false }` to any combinator, two `rec` closure values without a self value, with and
  without a capture, went from `NotCovered` ("position 2 is outside what the source reading takes") to `Accepted`.
  Landed as decision q1: the guard reads any combinator, both pinned tests in `proof/tests/capturing.rs` now expect
  `Accepted`, and the full suite passes with no census row moved (run `2026-11-16-q1-k1-suite`).

So only a first-class self value in the IR covers the nested shapes; the rewrite removes none of them.

**n2: a partial application of a literal `rec` as a value.** The question: both PAP rows of "What blocks the last
NotCovered rows" (`a_pap_of_a_self_recursive_combinator`, `a_pap_of_a_capturing_self_recursive_combinator`) are
blocked by H, L, Ev, P, M (and S, N). Under strict evaluation, `App(..App(Rec(Abs^k ..), v1).., vn)` with `0 < n < k`
and value arguments is a total, pure value. If the βv specialiser (`jit/specialise.rs`) and the trusted
`verify/spec_check.rs` accept it as a value, does each row move?

- Yes: both rows moved from `NotCovered` to `Accepted`, no other row moved, and none is `Rejected` (`VERDICTS` would
  read 36 / 4 / 0). Their gate work: 21,412 + 29,960 and 23,218 + 30,804 (build + check). The change is about 45
  lines: an `is_pap` test, a reducible arm in the specialiser and its replay, and `spec_check`'s value test.
- This erases a PAP that is syntactic and used once at specialise time. It goes around P, M and N; it does not solve
  them. A PAP built at run time stays `NotCovered`.
- Soundness is argued, not tested. No checker test feeds `n >= k`, a non-value argument, a variable head or `k = 0`,
  and the fuzz generator probably never emits a PAP (inference, not checked). The full suite passed (run
  `2026-11-16-spike-o5-full2`) before the last unit test was added; the final tree had no full run, and the guards
  were not run.
- A real version would need those checker tests, a home for `is_pap` that keeps `spec_check` independent of the
  specialiser, and updates to `VERDICTS`, the baseline, the golden census and the PAP rows' entries in "What blocks
  the last NotCovered rows".
