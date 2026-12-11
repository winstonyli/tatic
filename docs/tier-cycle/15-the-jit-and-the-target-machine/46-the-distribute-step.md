### The distribute step (2026-12-11)

The question: the specialiser's inlining leaves calls headed by an `if`, `((if c f g) a ..)`, which no reader of the
fragment covers, so the pipeline dropped the specialiser's work on most terms it changed. Does one more checked step,
pushing the arguments into the arms, recover them, and at what cost?

Before the step (the record of the parked entry "Calls headed by an `if`", deleted when the step landed).
`((if c f g) a ..)` is `Shape::OtherCall` (`jit/shape.rs#classify`), which
`jit/compile.rs#build_node`, `gate/reach.rs` and the gate's parser decline, and the specialiser's inlining makes it.
Measured (x1, run `2026-12-10-x1-spec-sites`, decline sites tagged in
`docs/superpowers/spikes/2026-12-10-m1-binder-dup-spike.patch`): the specialiser changes 788 of the 1806 distinct
terms of the census of run `2026-12-03-gatecov-census-fr`; its term compiles as it stands on none, curried on 28,
and is declined on 760, 715 of them at this shape (45 at an under-applied call whose curry then meets this shape),
so on these terms the pipeline nearly always installs the source and the specialiser's work is dropped; 4 of the
760 compile from no form. The census is mostly fuzz terms, so the share on other programs is not known. Surveyed
(u2, 2026-12-10, three surveys and a fact-check, read only): distributing the arguments into the arms,
`(if c (f a) (g a))`, keeps `lang/eval.rs#eval`'s order (c, the arm, a; a runs once) with no side condition, as one
more `Step` kind of about 10 lines that crosses no binder; the arms then are beta redexes the specialiser already
contracts. Its cost is tree size (the argument is walked once per arm, n arguments take n steps against
`MAX_STEPS`), not measured. The rival reads the shape in the fragment as one call shape whose head is any readable
term (the IR's `CallUnknown` already takes any callee), which edits three trusted readers and keeps the indirect
calls. Binding the arguments first is unsound (it runs `a` before `c`). Decided (v1, 2026-12-10): the distribute
step. Measured untrusted first (y2, `dist` and `dist_report` of the spike patch, runs `2026-12-10-y2-dist-report`,
`-y2-pipe-a`, `-y2-pipe-dist`, compared by `docs/runs/2026-12-10/scripts/r1_compare.py` and `r1_cap.py`; the two
replay inputs are in the report's run folder): specialising and distributing in turn to a fixpoint changes 1154 of
the 1806 terms and settles within 8 rounds on all; a certificate would take at most 205 steps (none over
`MAX_STEPS`); 820 of the rewritten terms compile as they stand, 333 once curried, and one does not (an ill-typed
test term, a call headed by an `add`). Through the whole pipeline at a 2^23 budget 1153 are `Accepted` against 1150
from the sources (4 gained, the one above lost), no term costs more gate work, and over the 1149 accepted both ways
gate work is 0.264 of before (median 0.285, least 0.020; 85 unchanged) and the wasm 0.313 of its bytes; of the 182
accepted over the 2^21 cap, 178 come under it and 4 stay over. No term reached the tree cap. That arm has no
certificate: the gate proved each module equal to the rewritten term, and the rewrite itself is unchecked.

The step as built (spec `docs/superpowers/specs/2026-12-11-distribute-step-design.md`, plan
`docs/superpowers/plans/2026-12-11-distribute-step.md`; decisions a1 and b1). The checker gains `Step::Dist`
(`crates/tatic/src/verify/spec_check.rs#dist`, fcced3f6, after the split of its loop into one contraction per kind,
4b8eb0de): `App(If(c, t, e), a)` to `If(c, App(t, a), App(e, a))`, every occurrence at once, with no side condition.
The specialiser (`crates/tatic/src/jit/specialise.rs#distribute`, 11a2f0c0) takes an `if`-headed spine in its one
search loop and distributes it argument by argument, one step per `if` under the argument, outermost first, reading
each redex off the current head; the arms are then spines the same loop reduces. The pipeline's code is unchanged.

Teeth. A planted bug, made by hand, seen to fail and undone (no run folder): at the top of `distribute`,
`if let &Term::If(_, t_arm, _) = s.resolve(head) { let redex = s.app(t_arm, args[0]); trace.push(Step::Dist { redex }); }`,
a `Dist` step for the then-arm's call before the head's own. `if_headed_calls_distribute_to_their_hand_built_forms`
then fails at the checker: step 1, "redex does not occur in the current term". The checker's own shape test is
`rejects_a_dist_step_off_its_shape`. The mutation test retargets `Dist` steps as it does βv steps and asserts two
corpus terms hold them, but adds little: both terms' `if`-headed calls are made by an earlier βv step, so every
retarget to a subterm of the source fails on shape or occurrence. `a_distributed_call_fails_and_answers_as_its_source_does`
compares `eval` on five sources and their distributed forms (a failing condition, a condition that is no `Int`, an arm
that is no function with and without a failing argument).

Acceptance, over the census's 1806 distinct terms (`docs/runs/2026-12-11/census-fr.tsv`) replayed through the pipeline
(`TATIC_REPLAY_PIPELINE`) on c50531b7 and on 11a2f0c0, compared by `docs/runs/2026-12-10/scripts/r1_compare.py`,
`r1_cap.py` and `docs/runs/2026-12-11/scripts/dist_accept.py`:

| budget | runs | Accepted before | Accepted after | lost | costlier | gate work, changed terms | wasm bytes, changed terms |
|---|---|---|---|---|---|---|---|
| 2^21 (production) | `2026-12-11-dist-pipe-base`, `-after` | 1619 | 1801 | 0 | 0 | 0.256 (882 terms) | 0.327 |
| 2^23 | `2026-12-11-dist-pipe-base23`, `-after23` | 1802 | 1806 | 0 | 0 | 0.254 (1064 terms) | 0.300 |

At the production budget 178 terms move from `NotCovered` (over the work budget) to `Accepted` and 5 stay over it; the
4 terms that compiled from no form (the table cap) are `Accepted`. Over the changed terms the per-term work ratio has median 0.283 at 2^21 and 0.269 at 2^23 (0.583 and 0.482 over
every term accepted both ways, the unchanged ones at 1; wasm bytes 0.406 and 0.351 over those), least 0.020, and no
term costs more. Of the 183 terms accepted over the 2^21 cap at 2^23, 178 come under
it (the bar was 170; the ratio's bar was 0.30). No term reaches the tree cap: the replay now writes the form installed and the tree size of the specialiser's term
(run `2026-12-11-dist-pipe-form`, verdict, work and bytes equal to `-after` row by row;
`docs/runs/2026-12-11/scripts/dist_form.py`), and of the 1806 terms 1153 install specialised, the largest a tree of 498
nodes against the cap of 16384, and one installs its source though the specialiser changed it, its tree under the cap
(declined for another reason). The work is a count
(`tatic_kernel::work`), so the runs needed no quiet machine.

The fuzz tests (run `2026-12-11-dist-suite`): of 1000 random terms 645 specialise, 197 with a distribute step, 564
compile, 410 of them from the specialised term (213 before), and 4376 compiled runs agree with `eval`. The
over-application fuzz installs 296 of its 300 terms (116 before; run `2026-12-11-dist-overapp-fuzz`), the other 4 over
the work budget, and none needs more than wasm's 100 tables (4 before; run `2026-12-11-dist-suite-all` failed on that
pin, which now reads 0).

Tests that pinned closure code on terms the specialiser now makes closure-free compile from the source: three
gate-mutant subjects, the dispatch rows of `gate_work_shape.txt` (unchanged) and the sequenced-dispatch linearity test.
The decompile mutation test also mutates each source's own module, and reads two calls of equal combinators as the
same value, as it did two closures of them.

Left open: folding on top of distribution (`PARKED.md`, "Folding constants and literal branches in the specialiser"),
and the two entries the step adds there (a duplication policy, `reducible` seeing through `if` arms).
