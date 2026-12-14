### The fold step (2026-12-11)

The question: after βv and distribution the specialiser's terms hold operators on two literals, `(lt 0 1)`, and `if`s
whose condition is a literal. It left them. An `if` on a bare literal is declined by the compiler, so the pipeline
installed the source; an `if` on `(lt 0 1)` had its dead arm compiled, gated and carried; and an argument such as
`(add 3 4)` is not a value and was not inlined. Does one more checked step, an operator on two literals to its value
and an `if` on a literal to its taken arm, let the pipeline install folded terms, and at what cost?

History (the record of the parked entry "Folding constants and literal branches in the specialiser", deleted when the
step landed). Both folds are sound in every context (`crates/tatic/src/lang/eval.rs#eval` never runs the other
branch). Surveyed and measured untrusted first (p2, r1, r4, 2026-12-10;
`docs/superpowers/spikes/2026-12-10-m1-binder-dup-spike.patch`, runs `2026-12-10-r1-fold-report2`, `-r1-fold-report3`,
`-r1-census-a`, `-r1-census-fold`, `-r1-census-fix`, `-r1-census-spec`, `-r1-pipe-a`, `-r1-pipe-fold`, compared by
`docs/runs/2026-12-10/scripts/r1_compare.py` and `r1_cap.py`). It was parked because the gain looked small and nothing
consumed a merged hash (the JIT cache is keyed on the source hash). Counts then: of 352 plain duplicates over 1099 test
roots, fold alone merged 4, the specialiser alone 58 and both to a fixpoint 118, so 234 would need an identity or more.
68 roots the pipeline declined compiled from the folded fixpoint, because 68 sources hold an `if` on a bare literal;
203 that compiled were declined from it. The specialiser's own term held an `if` on a bare literal on 105 of the 891
roots it changed, and all 105 were declined as they stood. Over the census's 1806 distinct terms at a 2^23 budget, a
fold changed 988; 786 of them still compiled, each cheaper (total 0.917 of before), and 198 no longer compiled (t2, runs
`2026-12-10-t2-why2`, `-t2-why3`): on all 198 the taken branch is a lambda under a lambda, the two become one lambda
of width 2, the closure reading declines the mixed widths, and the curry returns nothing because the term holds an
`I (\..)` of its own (`PARKED.md`, "Curry declines a base its replay cannot reach"). A canonical form applied by the
checker was the survey's first choice and was not built. Re-measured on top of the built distribute step, untrusted
(z3, runs `2026-12-11-z3-distfold-report`, `-z3-pipe2-a`, `-z3-pipe2-dist`, `-z3-pipe2-distfold`): fold changes 1215 of
the 1806 terms, all 1215 compile, and at 2^23 all are `Accepted`, at 0.564 of the distributed terms' gate work. With
that, neither reason for parking held. Left out: arithmetic identities (`(mul x 2)` against `(add x x)`, which need a
law step church-bv cannot state, as it has no `mul`), operand order, and a consumer for a merged hash.

The spike, on the built distribute step (spec `docs/superpowers/specs/2026-12-11-fold-step-design.md`, "Measured";
`docs/superpowers/spikes/2026-12-11-fold-step-spike.patch`), the 1806 census terms through the pipeline at the
production cap, each against run `2026-12-11-dist-pipe-after`:

| shape | run | Accepted (1801 before) | gate work, changed terms | longest certificate |
|---|---|---|---|---|
| one node per step | `2026-12-11-fold-spike-node` | 1805 | 0.587 (1210 terms) | 227 |
| a constant tree, or an `if` on one | `-fold-spike-const` | 1805 | 0.587 (1210) | 212 |
| bottom-up fold of the whole term | `-fold-spike-all` | 1805 | 0.587 (1210) | 205 |
| an `if` on a constant tree only | `-fold-spike-branch` | 1804 | 0.656 (1082) | 200 |

The step as built (spec above, plan `docs/superpowers/plans/2026-12-11-fold-step.md`; decisions f1, g1, h1). One node
per step, because it is as cheap as the other two shapes that install the same terms and puts no normaliser in the
checker. The commits, in order:

- e20457f3: the pipeline census replay writes one more cell, the length of the specialiser's trace.
- efe3438b: `PrimOp::value` (`crates/tatic/src/lang/term.rs`), an operator's value at width 64 in one place. `eval` and
  the closure trace call it, and so do the checker and the specialiser; `scripts/check/row_value_check.sh` fails on
  `row().value` anywhere else under `crates/`. The checker now trusts that function as `eval` does; its header says so.
- 94480a22: the fixtures the fold would empty (below).
- 1357ccb2: `Step` becomes a kind and a redex, `Step { kind, redex }` with `Kind::{BetaV, Eta, Dist}`, so a new kind is one
  variant and one arm in the checker's dispatch. No behaviour change.
- 209ed2ea: the checker's `Kind::Fold` and `spec_check.rs#fold`: a `Prim(op, Lit x, Lit y)` where the operator has a
  value to that literal, an `If(Lit k, t, e)` to its taken arm, every occurrence at once.
- ad241620: the specialiser. `specialise.rs#find_fold` returns the first fold redex (an `if` on a literal before
  anything under it, then the children in order, then an operator on two literals); the one loop looks for a fold once
  per turn, before the spine search, as it does for a distribute step. The oracle `replay` gains a `Fold` arm; the
  tests, the pins and the dead over-application sites moved with it.

The fixtures' three rules (spec, Testing 6). The fold empties any fixture whose point was a literal dead branch, so
each is classed by what its test asserts. (a) A property of a shape through the whole pipeline (mixed arities, the
curry, a callee that stays): the literal that made the shape reads a parameter instead. The three
`inconsistent_arity_*_instance` samples keep two live arities by spelling the second call as the let-bound `f 1` then
`2`; `mixed_arity_closure_loop` tests `n < 0` for its dead site; `twice_inc_n` is `twice_inc_5` with the 5 read from a
parameter, the new Goal 2 call target (census row 39). (b) One mechanism's own code on a fixed term: compiled from
the source (`gate/tests/gate.rs#unspecialised`), as for distribution. (c) A step on a shape `specialise` can no longer
reach (a distribute step under a constant condition): built with the walk called directly
(`jit/specialise/tests.rs#a_distribute_step_under_a_constant_condition_keeps_the_term_typed`). A literal stays where a
parameter would change what is typed: `typing.rs#infer` skips the other arm only when the condition is closed
arithmetic over literals, so with a parameter in the condition an ill-typed dead arm makes the source ill-typed and
`jit.rs#try_install` declines it. The dead over-application of a one-argument closure is such an arm, so
`inconsistent_arity_under_applying_instance`, `inconsistent_arity_loop_carried_parameter_loop` and
`inconsistent_arity_iterate` keep their literal, and the gate's reading of their dead site is pinned from the source in
`gate/tests/gate_reach.rs#dead_over_application_sites_are_accepted_from_the_source`. One call made while building:
`twice_inc_n`'s two self-call mutants are rejected at the pairing layer, not the shape layer, because its entry has its
callee's arity (`gate/tests/modules.rs`).

Teeth. A planted bug, made by hand, seen to fail and undone (no run folder): in `fold_contract`, the specialiser took
the other arm, `if k != 0 { e } else { t }`. `literal_folds_reach_their_hand_built_forms` then failed (the text is in
`docs/proven.md`). The checker's own cases are `accepts_a_fold_step_on_its_exact_shape` (each of the eight operators, an `if` on a nonzero literal and on
zero, a fold under a binder, two occurrences in one step) and `rejects_a_fold_step_off_its_shape` (the three
out-of-domain operator cases, a variable or an unfolded operator node as operand or condition, an application, a redex
that does not occur, a replay to the other arm) in `verify/spec_check/tests.rs`. The mutation test retargets `Fold`
steps as it does βv and distribute steps, and now asserts that some corpus trace holds a fold; the assertion that
`over_application_if_between_closures` holds a distribute step is gone, since that term's distribute steps are folded
away.

Acceptance, over the census's 1806 distinct terms (`docs/runs/2026-12-11/census-fr.tsv`) through the pipeline
(`TATIC_REPLAY_PIPELINE`) on e20457f3 (runs `2026-12-11-fold-pipe-base`, at 2^23 `-fold-pipe-base23`) and on ad241620
(`-fold-pipe-after`, `-fold-pipe-after23`), compared by `docs/runs/2026-12-11/scripts/fold_compare.py`:

| line | production cap (2^21) | 2^23 | bar |
|---|---|---|---|
| verdicts, before | Accepted 1801, NotCovered 5 | Accepted 1806 | |
| verdicts, after | Accepted 1805, NotCovered 1 | Accepted 1806 | at least 1805; all 1806 |
| verdict moves | NotCovered to Accepted 4 | none | none from `Accepted` |
| accepted both ways, work changed | 1801, 1210 | 1214 changed | |
| changed work ratio | 0.5867 (median 0.736, least 0.006, wasm 0.646) | 0.5660 (median 0.733, wasm 0.640) | at most 0.62; 0.60 |
| all work ratio | 0.6285 (median 0.945, least 0.006, wasm 0.698) | 0.6120 | |
| forms after | Accepted specialised 1353, Accepted source 452, NotCovered source 1 | specialised 1353, source 453 | |
| form moves | source to specialised 200; NotCovered specialised to Accepted specialised 4 | source to specialised 200 | none from specialised to source |
| longest certificate | 227, at `MAX_STEPS` 0, all steps 52209 | 227 | under 256, none at the limit |
| costlier | `0596e251ac` 1.888, `31007a8141` 1.075, `7d83c31dce` 1.012 | the same three at the same ratios | exactly these three |

Before the step the longest certificate was 206, all steps 46942, and 1149 terms installed specialised against 652 their
source. Every bar of the spec's Acceptance was met when the step landed except one, the cause of the third costlier
term, `7d83c31dce`; a follow-up the same day found it (below). The work is a count (`tatic_kernel::work`), so the runs needed no quiet machine.

The tree column never grows past 301 after the fold (498 before; the cap is 16384), so the copies below cost gate build
work, not size.

The three costlier terms. All three are `Accepted` before and after and install the specialised form both times; the
extra work is in the gate's build, not its check, which is lower for all three. The investigation (a throwaway probe
test that printed the source, the specialised term, the trace, the installed form, `gate_work` and the WAT, run on
e20457f3 and on ad241620; runs `2026-12-11-fold-costlier-after`, `-before`, `-after2`, `-before2`, `-pair-after`,
`-pair-before`, `-pair2-after`, `-pair3-after`, `-abl`, `-abl2`; no code changed and nothing committed) found no wrong or
wasteful fold step in any of the three traces. Trees are node counts; trace letters B (βv), D (distribute), F (fold).

| term | source tree | trace before | trace after | specialised tree before / after | build before / after | check before / after | total ratio |
|---|---|---|---|---|---|---|---|
| `0596e251ac` | 658 | 147: B128 D19 | 153: B126 D12 F15 | 233 / 221 | 419455 / 887609 | 90937 / 76102 | 1.888 |
| `31007a8141` | 573 | 116: B105 D11 | 121: B101 D6 F14 | 187 / 159 | 638150 / 702397 | 134383 / 127771 | 1.075 |
| `7d83c31dce` | 197 | 46: B41 D5 | 43: B36 D3 F4 | 75 / 64 | 224405 / 229653 | 49885 / 47957 | 1.012 |

The WAT and the tree get smaller (WAT chars 7834 to 6865, 12863 to 12344, 5812 to 5466), and the source form costs the
same in both builds and more than the specialised form in every case (`0596e251ac`: build 4281054, check 554455).

`0596e251ac` and `31007a8141`: both shown by ablation (the second in the follow-up below). Before the fold,
`0596e251ac`'s specialised term held
`(let (v1 (if (lt 41 47) 33 v0)) (lam (v2) ..))`, which
bound `v1` to an `if`, which is no value, so βv would not substitute it and the callee stayed a closure that took the
call's argument once. The fold turns the `if` into 33, βv then fires, the call's head becomes an `if`, and the existing
distribute step copies the call's arguments, one of them a non-value call, into both arms. In `0596e251ac` that argument
now appears twice, as `((let (v1 A) (lam (v2) -30)) (mul v0 41))` in one arm and the same with `v0` in the other. The
cost is the copy: on the printed after-term, replacing the argument by `5` in one arm gave build 590601, in both arms
256813 (two copies cost 631k); with the later arguments cut to `v0` as well, two copies cost only 116k. A copy's cost
grows with what follows it in the entry, about five times here from the trivial continuation to the full one; binding the
argument once before the `if` costs 280820 (run `-fold-costlier-abl2`), a shape the step set cannot reach and that
"The distribute step (2026-12-11)" calls unsound, since it runs the argument before the condition. A
hand-built pair differing only in whether the condition is a constant (fold against none) went from build 80843 to
107054 (+32%) with check flat; replacing the argument by `v0` made the fold cheaper (40056 to 34045), so the extra is the
copy and not the fold. That pair shows the direction only, not `0596e251ac`'s 1.89 times; a second pair with sequenced
`if`s after the call did not reproduce a cost either. That the cost per copy follows the work after it is inferred from the
ablations, not shown in general; a chain of sequenced `if`s grew faster than linearly (65k at 4 to 152k at 6).

`31007a8141`, ablated in a follow-up (decisions j1, k1 to k3; run `2026-12-11-k-costlier-ablate` on 9b53e850 with the
throwaway tests of `docs/runs/2026-12-11/patches/k-probe.patch`, input `docs/runs/2026-12-11/k-probe-in.tsv`, built by
`docs/runs/2026-12-11/scripts/k_probe_in.py` from the earlier probe's printed terms; each row is compiled as written
and its build and check counted). The copied argument is `((let (v1 (lam (v1) 38)) (let (v2 (lam (v2) (v1 v2))) v2))
(mul v0 v0))`, 15 nodes as installed (12 in the specialiser's term, before the curry), once in the term installed before the fold and once in each arm after it:

| term | build | check | total |
|---|---|---|---|
| after, as installed | 702397 | 127771 | 830168 |
| after, the copy in one arm a literal (first arm; second) | 663692; 664341 | 133366; 134596 | 797058; 798937 |
| after, both copies literals | 544791 | 89687 | 634478 |
| before, as installed | 638150 | 134383 | 772533 |
| before, its one copy a literal | 547580 | 101204 | 648784 |
| after, the argument bound once before the `if` | 564356 | 122695 | 687051 |

Without the argument the folded term is the cheaper one (634478 against 648784). The two copies cost 195690 where the
one cost 123749; that difference, 71941, less the fold's gain of 14306, is the whole rise of 57635. The copies do not
add: taking one away saves 31k to 33k, taking both 196k.

So the cost is a property of the folded shape, which exposes the distribute step's rule of copying every argument, and the
gate charges for it. The loop has no guard against copying a costly argument; `PARKED.md`'s "A duplication policy for
the distribute step" holds that, and these two terms are a new datum for it, since none is near the tree cap.

`7d83c31dce`: shown in the same follow-up (k2). Its build is up 5248 (+2.3%) and its check down 1928, so the total is
up 3320, 1.2%. The installed term is the curry of the specialised one before and after (the term applies a closure one
argument at a time), and `specialise.rs#curry` writes two adjacent binders as `\a. I (\b. ..)`, `I` the identity. The
two installed terms differ in one subterm. Before, it is `(lam (v2) (if (le -1 (if (lt 49 49) 24 24)) L (lam (v3)
-32)))`, L being `(lam (v3) (if (le v1 v1) 25 v1))`: the second lambda sits in an arm, so the curry leaves it bare (it writes one `I` in this subterm before the fold and two after).
The fold removes the `if`, L comes to lie directly under `(lam (v2) ..)`, and the curry writes `(lam (v2) (let (v3 L)
v3))`. The module then holds one more identity function (`local.get 0`; the function count is unchanged, the dead arm's being gone) and calls it (13 calls to 14; one table entry
fewer, the dead arm's), and the gate builds a proof of that call. Along the chain, each term compiled as written:

| term | build | check |
|---|---|---|
| before, as installed | 224405 | 49885 |
| the inner `if` folded, condition `(le -1 24)` | 222795 | 49299 |
| and the live arm wrapped, `(let (v3 L) v3)` | 234819 | 50316 |
| after, as installed (no `if`, no dead arm) | 229653 | 47957 |

So the wrapper costs 12024 of build and 1017 of check here, and the two folds save 6776 of build and 2945 of check: the
`I` the fold exposes costs more to prove than the `if` and dead arm it replaced. Controls: the wrapper on the dead arm
instead costs 11741 of build, on both arms 27550 (again more than twice one); L in both arms is 224878 and 49993; a
condition reading `v2` in place of the constant, 223025 and 49298. The same shape folded standalone is cheaper (build
41564 to 20720), so what an `I` costs depends on the term around it, as a copy's cost does (inferred from these rows,
not shown in general). `PARKED.md`, "The curry's identity is a call the gate proves", holds the cost.

Copies outside the fuzz terms (k3). The repo has no corpus of real programs to replay: its hand-written terms are the
41 named rows of `gate/tests/baseline.rs#census`, two of them held out, and 1722 of the census's 1806 rows come from
the four random-term tests. A throwaway test (the same patch; run `2026-12-11-k-copy-census2`, after
`-k-copy-census`, which failed on a relative input path; rows in `docs/runs/2026-12-11/k-copies.tsv`: kind, name, trace
length, distribute steps, those whose copied argument is no literal, variable, lambda or `rec`, the largest such argument and
their sum, in nodes) counted the copies in each term's trace on 9b53e850. Of the 41 hand-written terms 19 have a trace,
2 a distribute step, and 1 copies a non-value, of 3 nodes
(`tail_recursive_loop_with_if_between_closures_self_call_arg`); the two held-out terms have an empty trace and install
their source. The fold moved the gate work of 9 hand-written rows in `crates/tatic/tests/golden/gate_work_census.txt`
(ad241620), all down. Of the 1806 census terms 722 have a distribute step and 155 copy a non-value: by a term's largest
such argument, 95 under 10 nodes, 30 of 10 to 19, 30 of 20 or more, the largest 85. Those 155 together cost 0.524 of their gate work
before the fold (148 cheaper, 5 equal, 2 costlier, the two above). So a copied non-value is common in the fuzz terms
and seldom the larger cost, and the hand-written terms hold almost none; whether real programs copy large arguments
is not answered, there being none to replay.

Where the build's work goes (l2, l3, 2026-12-12). The k rows again with throwaway counters in the proof generator
(`docs/runs/2026-12-12/patches/l-probe.patch`; run `2026-12-12-l3-stages3`, read by
`docs/runs/2026-12-12/scripts/l_stages.py` and `l_positions.py`; the counters cost no work, every build count is as
in the tables above). A second copy does not always cost more than the first: for `31007a8141` the first copy added costs about
163k and the second 33k (build and check), for `0596e251ac` 334k and 297k (build); the second identity in
`7d83c31dce` does cost more, 15.5k after 12.0k (build). What the
counters show instead, for `31007a8141` as installed after the fold: of 702397 of build, the statement is 77845 and
the proof 624552; in the proof, 411902 is `whnf` in `sim.rs#sim_step` (putting the two sides in head normal form
before each step of the walk), 56972 is stating the callees' laws as hypotheses, and the entry alone is 373812. The
entry's walk, by where the copied argument sits:

| term | walk steps | walk work | entry's proof |
|---|---|---|---|
| after, both copies literals | 97 | 162385 | 262839 |
| after, one copy in an arm | 203 | 241346 | 353443 |
| after, a copy in each arm | 177 | 256242 | 373812 |
| before, one copy ahead of the `if` | 90 | 246710 | 332501 |
| before, that copy a literal | 78 | 193882 | 271534 |
| after, the argument bound once before the `if` | 79 | 195658 | 270254 |

With a call in one arm the walk's steps double (97 to 203; 177 with a call in each arm). Why is inferred from the
memo's miss counts (10, 22, 14 in the first three rows), no counter shows it: the source and the machine both carry
the rest of the function in each arm, and the walk's memo of continuations (`sim.rs#cont_rel`, keyed on binder depth
and the two terms) does not match under the call's two binders, so the rest is walked again. That inference was tested the same
day and found no plain depth miss (m4, run `2026-12-12-m4-misses`): of the memo's misses over the whole
proof (27, 41 and 35 for the three rows, where the entry's own are the 10, 22 and 14 above) no earlier pair equals
the missed one after shifting to its depth; the counter was not run on a pair it should catch. A continuation that differs in
the values it captured is not seen by that test. By kernel worker (m3, run `2026-12-12-m3-kinds`) the proof's
624552 is 323413 of `shift`, 195098 of `whnf` steps and 106041 of `instantiate`; both are followed up in
`docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`. It is next to the copied
continuation of `PARKED.md`, "A join continuation at a non-tail `If`", and not shown to be the same thing. A step's
work is not constant either (the 90-step row costs 246710, the 97-step row 162385), so the count of steps does not give the work;
that a step's `whnf` grows with the term still to run is inferred from these rows and the earlier ablations, not
shown. A call is dear beside the code around it: in
`7d83c31dce` the four-instruction function that gains the `I` call goes from 4195 to 12529, the `I` itself is 828, the entry 2112 more
and the statement 724 more, about the 12024 measured. Negative result: memoising a callee's closed proof per position
(`sim.rs#closed` rebuilds it for every caller) changed nothing for `31007a8141` and 1216 for `7d83c31dce` (run `2026-12-12-l3-memo-ablate`, a spike not kept); nearly every position has one caller there.

The identity over the census (l2; run `2026-12-12-l2-identity-census`, rows in `docs/runs/2026-12-12/l-identity.tsv`:
hash, form, whether the installed term is a curry, its count of `I (\..)`): 251 of the 1806 terms install a curry, and
they hold 1117 identity calls, at most 25 in one term. Those 251 terms do 86818846 of the census's 204738664 of gate
work. At 12.0k to 15.5k of build a call, the one calibration there is (`7d83c31dce`'s first and second), the identity calls
are 13.4 to 17.3 million, 6.5 to 8.5% of the census's gate work and 15 to 20% of the curried terms'. That is an estimate: no build without the calls exists to
measure against.

The fuzz tests' counts are in `docs/proven.md`. Runs `2026-12-11-fold-fuzz-lines` and
`-fold-suite` were recorded on `209ed2ea` plus the specialiser change committed as `ad241620`; the suite passes, 386
tests. The over-application fuzz installs 300 of its 300 terms (296 before; 0 over the table cap).

The proof's work by phase (SP1 of `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`; run `2026-12-12-sp1-phases3`, counters `docs/runs/2026-12-12/patches/sp1-counters.patch`, read by
`docs/runs/2026-12-12/scripts/sp1_read.py`), pooled over the 16 distinct probe rows (variants of two terms, `31007a8141` and `7d83c31dce`; the rows of
`docs/runs/2026-12-11/k-probe-in.tsv`), 5823582 of kernel work inside `prove`. Every figure is kernel work: a memo hit
and a scan outside the kernel count nothing, and no time was measured:

| phase | work | share | whnf steps | shift | instantiate |
|---|---|---|---|---|---|
| the walk's `whnf` of the machine side | 3777269 | 0.649 | 1675987 | 1283247 | 818035 |
| the body's statement pieces (`Ctxt::new`, `real`) | 1046703 | 0.180 | 0 | 923684 | 123019 |
| the callee-law hypotheses | 578792 | 0.099 | 0 | 480903 | 97889 |
| the walk outside its `whnf` | 196832 | 0.034 | 0 | 196832 | 0 |
| the rest of the generator | 144900 | 0.025 | 0 | 144900 | 0 |
| the walk's `whnf` of the source side | 79086 | 0.014 | 9126 | 26161 | 43799 |

The whnf of a frame's slots costs nothing (every one is a memo hit). The walk outside its `whnf` is small: 3.4%, of
which `Cx::at` is 3.3% (1.5% on variables, 1.8% on terms); its rule scan does no kernel work and is not counted. The
shift is in two places: inside the machine side's reduction (1283247, 22% of the proof), and in building the pieces
and the law hypotheses (1404587, 24%), which together are 28% of the proof; each `proof_open` builds its own (the
counters give totals, not how often one piece is rebuilt). `Cx::at` on a variable costs one unit when the depth
differs (78% of its 1121780 calls) and none when it does not: 871462, 15% of the proof.

Steps that re-walk a pair the walk has met (same depth, machine term and source term) and the continuation memo does
not catch: 130 of the 351 walk steps of `31007a8141`'s proof, in about 20 runs, the longest 82 steps; 15 of 104 for
`7d83c31dce`. Their `whnf` is expected to hit the region's memo (not counted apart), so a memo on the walk saves at
most their share of the 3.4% in work; their share of time is not measured.

The continuation memo's misses, each against the nearest earlier pair at its depth, counting the subterms that
differ. In the row with one copy a literal (the entry's walk 203 steps, 363 over all positions) 10 of the proof's 41
misses have an earlier pair at their depth. For 8 of them an earlier source continuation has the same closed head; for
7 of those the source continuations differ in 10 to 13 subterms and the machine continuations in 42 to 526, and for
the eighth in 3 and 10. So the source side looks like one remainder applied to other arguments, which is how
`Cx::lift` builds a continuation over its captured values, and the machine side is not shared in that form (inferred
from the counts: the pairs were not read, and the same-head pair was not shown to be the nearest one). In the other
rows nearly every miss is the first pair at its depth (33 of 35 as installed).

Calls headed by a literal lambda over the census's installed forms (run `2026-12-12-sp1-lets2`, by tree occurrence):
1117 `I (\..)` in 251 terms as counted above; 2082 others with as many arguments as binders (899 terms); 1144 with
more arguments than binders (491 terms); none with fewer. Each is at least one let in `docs/syntax.md`'s sense (a
lambda of two binders applied to two arguments is two), lifted to a function and called as the identity is; what one
costs the gate is measured below.

Five follow-ups (2026-12-12; all kernel work unless a time is named, and every time is of the test profile, opt-level 1 with debug assertions,
under the counters). Patches `docs/runs/2026-12-12/patches/s1-grouping-spike.patch`, `s45-counters.patch` and `s2-th3-b1.patch`
beside it; readers `docs/runs/2026-12-12/scripts/s1_read.py` and `s5_read.py`.

The grouping read from the term, with no curry (run `2026-12-12-s1-grouping-spike`; the reading alone, the builder
was not run under it; the rule is `docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`'s).
All 1806 census terms compile today and all are read by the rule. Of the 251 that need the curry today, 59 read flat,
56 nested by the first walk and 136 by the second; of the 1555 others the rule reads 308 flat and 1247 nested (today's reading of them was not run
beside it). No
census term needs a `Rec` expansion; 18 of the 54 hand-written rows do (`gate_reach.rs#SHAPES`,
`test_corpus.rs#rec_expansions`, three more), and each expansion without `I` is certified by an `Eta`-only trace.
The most classes in one module is 10. Read always unary instead, every term is still read, with 9670 positions
against 6368 (each a function the gate proves), 5057 classes against 2057, at most 28 in one module, and 1979 known
callees of two or more parameters split in 794 terms. All 367 terms the rule reads flat have a closure call or value
of two or more parameters (548 sites, 849 values). Tables per module were not counted.

What a let costs the gate (run `2026-12-12-s3-lets`, inputs `docs/runs/2026-12-12/s3-let-in.tsv`, gate build plus
check):

| Term | inlined | with lets | per let |
|---|---|---|---|
| one let | 29331 | 47387 | 18056 |
| two nested | 30261 | 61416 | 15578 |
| three nested | 30712 | 76410 | 15233 |
| one let, one capture | 29731 | 48590 | 18859 |
| one let, three captures | 31401 | 51944 | 20543 |
| a let in each arm of an `If` | 31961 | 64744 | 16392 |

So a let costs 15 to 21 thousand of build plus check, 13.4 to 18.0 thousand of build alone, about what the identity
call does (12.0 to 15.5 thousand of build above). At the build rate the census's 2082 exact calls of a literal lambda
are 28 to 37 million, about twice the identities' 13 to 17 million (an estimate from small hand terms, not a census
run; the 1144 over-applied calls are left out). The one hand row with a let in a `rec`'s body around its self call
is not compiled; the reason was not captured (inferred: the lifted body would hold the self binder as a value, which
`gate/reach.rs#var` and `jit/lower_wat.rs` refuse).

Re-walked pairs are cheap (run `2026-12-12-s5-rewalk-time`): the subtrees under a repeated pair are 18254 of the
5823582 (0.31%) and 2.1 of 3486 ms (0.06%): cheap, as `whnf` memo hits would make them (no hit was counted), so a
memo on the walk saves at most that. The walk was 17% of `prove`'s time in that build against 70% of its work: not a
measurement to act on (opt-level 1, counters in the path), but a release profile would say whether work is where the time is.

The doubled walk's misses, read (run `2026-12-12-s4-miss-pairs2`): 9 of the 41 misses of the row with one copy a
literal have an earlier continuation with the same closed source head, each 4 binders shallower (the other 32 have
none, as none of the installed row's 35 do). Lifted by 4, the earlier source continuation differs from the missed one
in 0 to 2 arguments, each a variable with another index (`#5` then, `#1` now; read as the second copy's binder where
the first copy's was, not checked against the binders), and the machine continuations differ in 1 to 9 subterms.
The counts above (10 to 13 and 42 to 526) compared at equal depth, unlifted. So for those 9 the second copy walks
the same remainder over its own variables, which is the survey's reading and what the m4 test (equal after
lifting) could not see; the step count's doubling was not attributed step by step.

One `Ctxt` per `proof_open`, its pieces first built at the head telescope's depth (run `2026-12-12-s2-th3-b1`; 12
lines into `sim.rs#proof_open` and 2 out beyond the counters, nothing trusted): the proof's work over the 16 rows falls from 5823582 to 5058681 (13%), the law
hypotheses from 578792 to 29999 and the pieces from 1046703 to 832138; gate build falls 10 to 14% on each of the 18
rows (16 distinct; 702397 to 629808 for `31007a8141`), check moves at most 0.4%, and every row is still accepted. Whether the
proof terms are identical was not compared.

Four more (2026-12-12; kernel work unless named otherwise). Patches `docs/runs/2026-12-12/patches/c2-flat-call-worth.patch`,
`c3-arity-check.patch`, `c4-head-scope.patch` and `c5-expansion-demand.patch` beside it; readers
`docs/runs/2026-12-12/scripts/c3_read.py`, `c4_read.py` and `c5_read.py`.

One head scope for the whole proof (run `2026-12-12-c4-head-scope`; the change is in `sim.rs` alone, nothing trusted,
and its patch carries the SP1 counters under it; `sim` tests 28 passed, run `2026-12-12-c4-sim-tests`): `prove` opens
the probe and the head telescope once, builds one `Ctxt` there with every reachable piece, and builds each
position's proof once at that depth, applied to its callees' proofs through the same law hypotheses; `closed`, its
eta lambdas, the per-position telescope and the per-position `choose_fn` go. All 18 probe rows are accepted. Summed
over them (two are repeats):

| | baseline | shared `Ctxt` | one head scope |
|---|---|---|---|
| gate build | 7336894 | 6468164 | 5976321 |
| gate check | 1469582 | 1470638 | 1334476 |
| total | 8806476 | 7938802 | 7310797 |

So build is 0.815 of the baseline and 0.924 of the shared `Ctxt`, and check falls 7 to 12% on every row where the
shared `Ctxt` left it alone (cause not looked for). Over the 16 distinct rows the proof's work is 4625329 against
5823582 and 5058681, and the machine side's `whnf` is unchanged (3778837 against 3777269); the pieces phase reads
425259 against 1046703 and 832138, though what that label covers shifts between the three shapes. The probe rows are variants of two terms with tree-shaped call graphs; a callee with two
callers was not tried, the proof terms differ from the baseline's, and the suite and its gate-work goldens were not
run under it.

Built 2026-12-12 (plan item TH3; runs `2026-12-12-e3-sim-tests`, `2026-12-12-e3-tatic-suite`; nothing trusted changed):
`sim.rs#Head` holds the one scope, with a guard that a piece, a law or a proof is asked for at the head depth and a test
that it trips; a diamond (one callee, two callers) is proved and the kernel accepts it, as it did before the change. The
gate-work goldens moved on all 61 rows with every verdict unchanged: the census rows' build falls 830659 to 699198
(0.842) and check 604733 to 580087 (0.959); the shape rows' build 5366485 to 5245818 (0.978), where the large
doubling and self-call rows hold a single position and move by 34 build, and check 3760555 to 3713378 (0.987).

What a flat closure call is worth (run `2026-12-12-c2-flat-call-worth-4`): six loops of 40 million iterations whose
body calls a closure of two or three parameters passed as an argument, compiled flat and through `compile_curried`,
run in wasmtime with its fuel as the count (it repeats exactly) and timed on a second
engine, arms interleaved, best of 7, at opt-level 1 under other sessions' load:

| Loop | fuel an iteration, flat | curried | ratio | wall ratio |
|---|---|---|---|---|
| two parameters | 27 | 69 | 2.56 | 6.5 |
| three parameters | 30 | 119 | 3.97 | 12.6 |
| two, one capture | 30 | 77 | 2.57 | 6.9 |
| chosen by an `If`, bound by a let | 40 | 82 | 2.05 | 3.0 |
| the same, both capturing | 43 | 90 | 2.09 | 3.1 |
| two calls an iteration | 41 | 125 | 3.05 | 6.1 |

A curried call costs 42 to 47 more fuel for each argument past the first (47 where the closure captures), and
allocates a closure for it that a tail loop does not free (inferred from one fault: in the run at 200 million
iterations the curried three-parameter loop stopped on a memory fault at the 4 GiB end of linear memory, run
`2026-12-12-c2-flat-call-worth-2`). Why the wall ratio exceeds the fuel ratio was not
separated (allocation and page faults, or the indirect call's own cost). These are synthetic loops that do nothing but the
call, the worst case, and the flat arm ran only 60 to 170 ms; a closure of one parameter has no curried form to
compare (`curry` returns none); the curried arm is the whole of `curry`'s output, identities included, not its
nesting alone. A flat build declines an `If` in head position (`((if c g h) x n)`).

An arity check in the nested reading (run `2026-12-12-c3-arity-check`, on the grouping spike): `solve` refuses a
module when a hop's head class has members and the class of that hop's result, the next hop's head, has none. It
refuses `(let (f (lam (a) (add a 1))) (f 1 2))`, which the gate accepts today (PARKED "Closures of more than one
arity in one module"), and none of the 1806 census terms under the rule or read always unary (a term read flat is
not examined, and how many nested over-applications the census holds was not counted); of the 54 hand rows it
newly refuses one, a live over-application that is declined today anyway. Five test outcomes change with it on.
Two are the intended refusal: the lib test of that term, and the fuzz test of over-applied ill-typed terms, which
stops at seed 15 because the term is no longer declined as ill-typed (later seeds not run). Three are an
over-application behind a branch that is constant false, which the tests pin as accepted: two lib tests and one
golden term (`inconsistent_arity_loop_carried_parameter_loop`).

Who needs the `Rec` expansion (runs `2026-12-12-c5-expansion-demand`, `2026-12-12-c5-census-replay`): over the lib
suite, 141 distinct terms reach `compile_candidate`; 10 compile through a curry trace with an `Eta` step, from 12
tests, none a generator by name (one was read: fixed terms; lines from unnamed threads were attributed by order;
whether a curry without the expansion would also compile them was not tried), and 8 through a curry trace with
no `Eta` step. The census replays with no `Eta` step in any of its 1806 terms, which
bounds nothing: its rows are the installed forms, and the hashes the suite logs for the hand tests it names are not
among them. The generators live in the integration test `compile_fuzz`, which was not counted.

Three more spikes and a survey (2026-12-12). Patches `docs/runs/2026-12-12/patches/e1-scan-before-the-walk.patch`,
`e4-lean-expansion.patch` and `e6-expansion-demand-fuzz.patch` beside it; readers
`docs/runs/2026-12-12/scripts/e1_read.py` and `e6_read.py`.

A scan before the walk (run `2026-12-12-e1-scan6`, on the grouping spike; the reading alone, no build, gate or
answer): a lambda that is a direct argument of a literal-lambda head takes its count from the uses of its parameter
in the head's body (every use a call of its whole chain: the chain; every use a call of one smaller count of two or
more: that count; anything else: one), every other value takes one, a head keeps `min(m, a)`, and a site is read
flat when its head's class holds a flat value. The value counts are syntax; the site's flag still reads the walk's
classes before the fixpoint, so it is not wholly decided before the walk. No `nest`, second walk or `widths_agree`.
Over the 1806 census terms:

| | occurrence rule | scan | scan, also through a head's result |
|---|---|---|---|
| positions (always unary: 9670) | 6368 | 6966 | 6340 |
| of the 367 flat terms, wholly flat | 367 | 143 | 364 |
| of their 548 wide call sites, flat | 548 | 244 | 545 |
| of their 849 wide values, grouped | 849 | 244 | 846 |

The rule's column defines the last three rows' sets (the 367 are the terms it reads flat), so it is the reference,
not a score. The positions split: on the 367 flat terms the scan has 606 more than the rule and the extended scan
4 more; on the 136 second-walk terms they have 8 and 32 fewer; on the 1303 terms read nested at once all three
agree. The scan as sketched loses 604 of the flat terms' wide values, 600 of them of one shape, in 220 terms (624
in 231 over the whole census): a closure returned by a head's body (an `If` of lambdas) and called by that head's
over-application; the third column follows that one shape and is a recogniser for it, with whether code outside
the census has the shape unknown. Both read every term the rule reads (one census term, a `Rec`
value passed to a `Rec` head, only on the expanded base, where the rule reads it unexpanded), all 54 hand rows, and
the 136 second-walk terms in one walk; where the per-position counts differ from the rule's (7 of the 136 for the
scan, 18 for the extended one) the scan groups more. The only check
that the readings are sound is the spike's count of privacy violations after the solve, 0 over all rows. A module
with flat and nested sites side by side was read only: `Reach.nest` is one flag a module, so the builders were not
tried on it.

The lean `Rec` expansion (runs `2026-12-12-e4-lean-lib`, `2026-12-12-e4-lean-integ`, `2026-12-12-e4-innerfirst`):
`curry` records each eta redex as it builds it and emits them outermost first after the `I` steps;
`spec_check.rs` is untouched. Lib 363 passed as before with two assertions edited (see below), `compile_fuzz` 7 and
`golden_wat` 4; with the order reversed one test fails at the checker ("redex does not occur in the current
term"), so the order is needed and exercised. Sameness was compared on base hash, trace length and `Eta` count
over the 51 traces a probe line printed during the suite, not on the terms. 33 lines in, 84 out, about 61 of them the reconstruction (`contract`, `eta_shape`, the replay).
`strip` and the `I` half stay while `I` exists. Two things a real version must not copy: the spike turns a refused
curry trace into a plain decline, which takes the curry out of `compile_fuzz`'s no-bad-trace assertion, and a base
that already holds an `I` redex or an eta redex is refused by a failed check where `curry` returned none (the two
edited assertions, in `jit/specialise/tests.rs`). The run rows of the spike name the worktree's commit, not
5ec503de, the tree it ran.

Who needs the expansion, the generators counted (runs `2026-12-12-e6-integ`, `2026-12-12-e6-lib`,
`2026-12-12-e6-ctl`): `compile_fuzz` and `golden_wat` compile 3119 distinct terms, 541 lines through a curry trace,
none with an `Eta` step. That is by construction: the generators emit a `Rec` only as the entry or saturated
(`testing/fuzz_gen.rs`), and `curry` expands only a non-entry `Rec` of two or more binders or an under-applied
one, so the fuzz says nothing either way. The lib suite's 10 hand-written terms are the demand: with the expansion
alone switched off all 10 fail every compile attempt, and the 567 curried lines without an `Eta` step compile by
the same path as before. No trace in any log has a distribute or fold step, so a curry trace is `I` steps and
`Eta` steps only. The stored patch is the state of the third run; the first two used a wider print condition.

Where a loop's closures go (a reading of the code, not a run): compiled code takes a closure's environment from a
bump allocator that nothing frees (`tatic-wasm/src/print.rs#emit_allocator`, `jit/lower_wat.rs#push_closure_env`);
the host zeroes the pointer before each top-level call (`jit.rs#invoke`) and a tail loop never does. So the fault
above is not the curry's alone: by this reading any loop that builds a capturing closure which escapes as a value
keeps it until the call returns (only the curried loop was run; a lambda that is lifted or inlined allocates
nothing), and the curried form adds one record for each argument past the first. An installed module answers a
trap there and is not retried in the interpreter. Parked as "A tail loop never frees what it allocates".

The extended scan built (2026-12-12; patch `docs/runs/2026-12-12/patches/g1-per-site-forms.patch`, readers
`docs/runs/2026-12-12/scripts/g1_read.py` and `g1_cmp.py`; runs `2026-12-12-g1-count-scan`,
`2026-12-12-g1-base-probe`, `2026-12-12-g1-after-probe`, `2026-12-12-g1-tatic-suite3`; kernel work, no timing): the
reading hands each closure call its own form (`Reach.nested`, one flag a call, in place of the module's `nest`)
and each lambda value its count, and the gate's source reading and the builders follow it. `nest` and `nest_calls`
are deleted; `widths_agree` is not, as the scan's sketch had it, but becomes a check a hop (every member of the
head's class has the hop's argument count; a class with no member passes at any width, where the flat mode
refused two widths), now the one guard between the scan's counts and the reading. Trusted files touched:
`gate/reach.rs`, `gate.rs`, `jit/shape.rs` and tatic-wasm's `machine/source.rs`.

By the earlier spike's scan (the built tree's own split was not recounted), no census module mixes a flat site of
two or more arguments with a nested one: of 1806, 18 hold a grouped value beside a one-parameter value, and those
build and are accepted without the curry. Of 8 hand-written modules, three (m1, m3, m4) have a flat and a nested
site of two or more arguments side by side; built as direct rows with no specialiser, all 8 are accepted and agree
with the interpreter on the samples, where six were declined before. Over the replay's 1870 rows no verdict
changes (1869 accepted and one not covered, before and after: the replay has no declined row that could turn),
and the answer hashes are equal, though the samples do not reach the closure code of those rows, so that equality
says little. Outside the replay, 28 of the 34 shapes pinned as declined are now read. Gate work is 0.839 of
before (build 0.799, check 0.925); by the rule's groups, with the shape and hand rows the reading puts in each,
0.774 over 369 flat rows, 0.934 over 1331 nested, 0.792 over 159 second-walk. Nearly all of it is the 273 rows
that leave the curry (0.614); the 1577 whose form is unchanged and uncurried are at 1.000. Rows compiled through
the curry fall from 291 to 19, 18 of them `Rec` values or captures and one a term that newly needs it; two terms
cost more (50959 to 84764, 41610 to 64359).

What is not shown: 18 of the tatic crate's 387 tests fail under the spike, and tatic-wasm's suite was not run. Two
are a gap: the closure-containment oracle (`closure_trace`) still takes a lambda's whole chain as its arity, so
containment is unchecked for per-site forms. The other 16 meet a changed behaviour, but not all are pins of the
old route: shapes pinned declined that now read, goldens, and tests that assert a curried install are; three
refusal or agreement tests stop at a path assertion before their own check (a wrong-arity closure off the samples,
an ill-typed mixed-arity term, the review-focus shapes); the test of six ways a call reaches a closure of another
width stops at its first case, so which of the six still refuse is unknown; and the `call_indirect` mutant test
moved three fixtures' layer counts (no mutant accepted). No test or mutant was written for the new trusted code,
and no run shows the per-hop check refusing anything (one with a planted fault does, below). The scan itself has two special cases (a self call handing
the parameter back, a pass-through to a literal head's parameter) where one fixpoint over parameter uses should
stand.

The scan as one fixpoint, and a containment oracle that reads each site (2026-12-13; two spikes on the tree above, as
patches `docs/runs/2026-12-13/patches/i2-scan-as-fixpoint.patch` and `i3-per-site-oracle.patch`, both cumulative from
the commit the tree above was a patch on (the first holds the tree above and the solver, the second the oracle too); reader `docs/runs/2026-12-13/scripts/i2_read.py`; hand modules
`docs/runs/2026-12-13/i2-hand.tsv` and `i3-hand.tsv`; runs `2026-12-13-i2-g1-detail-probe`,
`2026-12-13-i2-after-probe-directed`, `2026-12-13-i2-hand-directed`, `2026-12-13-i2-tatic-suite-directed`,
`2026-12-13-i3-containment`, `2026-12-13-i3-census-final`, `2026-12-13-i3-plant-skip`, `2026-12-13-i3-plant-only`,
`2026-12-13-i3-paths`,
`2026-12-13-i3-tatic-suite`; kernel work, no timing; nothing landed).

The scan's use counts become one solver. A node is a lambda's parameter or the value its body returns, keyed by the
lambda's hash; its value is "no use seen", "every use calls it with n arguments" (n of 2 or more) or 1; a use
lowers a node, a parameter passed on depends on the node it is passed to, and the greatest solution is taken before
the walk, charged to the walk's step budget. The cases for a hand-back, a pass-through and a closure returned by an
over-applied head are gone from the use counting. The scan still dispatches on the call head (a parameter, a self
call, a literal lambda, anything else) and on whether the call is saturated, under- or over-applied, a test the walk
repeats; the code that reads the solution clamps it against the value's own chain (a `Rec` keeps its whole chain or
the term is not read); and the value 1 stands both for a call with one argument and for any other use. A first cut that merged the flows as
equalities read one hand module less grouped than the cases did, so the flows are directed. Over 1876 probe rows no
column differs from the cases' tree, the per-position counts and per-site forms included, so on the census (1806 of
the rows) the generality buys nothing; of 6 hand modules written for it, three read more grouped (work 93822 to
56557, 96844 to 66278, 97584 to 80036) and three the same, one of which (a pass-through and a hand-back) does not
reach the case it was written for, its head being a bound parameter. The scan grows from about 115 lines to about
220 (94 to 176 without comments), and it charges the step budget a second time for each node, so a term near the
budget is refused sooner; none was tried. Lost, by reading the
code and with no term built for it: the result node is per hash, so two calls of one head over-applied by different
counts both read 1. Also by reading only: a literal lambda written as the argument of a self call is always read
count 1, since the walk does not consult the solution there; where the `Rec`'s parameter is called with two or more
arguments the per-hop check would then refuse the module. The scan has no unit test, and the module's header comment
still describes the deleted flag. Against the tree rerun today the earlier record changes in two rows: the two terms
said to cost more are at their old work (41610 and 50959), and 18 rows compile through the curry, not 19 (the
spike's author puts it to scan fixes later than the recorded run; not checked).

The containment oracle (`testing/closure_trace.rs`) then derives each lambda occurrence's count and each call's form
from its own evaluation: a first pass runs the finest tree (every lambda value takes one parameter) and records how
many arguments each call hands the closure it enters, and a second pass rebuilds the tree with those counts and
checks containment, with a new check that a flat call enters a closure of exactly its argument count. It calls
none of the reading's scan. It is not wholly independent: where no run enters an occurrence or reaches a site it
copies the reading's value, so the comparison there is the reading against itself (census: 9,558 of 27,995 counts,
34.1%, and 2,599 of 15,643 forms, 16.6%); where the reading is finer than the trace it takes the reading's count (3
occurrences in all runs); and it shares the reading's definition of a count, the number of arguments a closure is
called with, so a misreading common to both would pass. With the term's own literals added to the argument grid, the census replay (1806 terms) runs closure
code in 1399 of the 1404 terms that have closure sites and hits 83.3% of the sites (17,971 of 21,579), over 12.7
million closure calls, with no containment or width violation and no mismatch with the reading; the two
containment tests pass. Nothing counts the census modules with a flat and a nested call of two or more arguments
side by side, so that case still rests on hand modules. A planted fault (the first nested call of two or more
arguments marked flat, the per-hop check skipped) fails the fixture test and 6 of the 14 hand modules (the 8 above
and the solver's 6), by the comparison of forms, not by containment; the 800 generated terms do not notice it
(inferred: no such call among them; not checked), and the census replay was not run with it. With the per-hop check
on, the reading itself refuses the planted terms (10 fixtures and the same 6 modules), the first recorded run in
which that check refuses anything. One kind of fault was planted, and the plant is not in the patch.

The four tests that stopped at a path assertion, with that assertion turned into a print: the wrong-arity closure off
the samples, the ill-typed mixed-arity term and the review-focus shapes pass their own assertions, as do two
agreement tests of the compiler that had failed only in the path helper. The test of six
ways a call reaches a closure of another width fails in all six: the compiler now accepts each term and the reading
takes it, and the rejections it sees are of the old by-width lowering, which the compiler no longer emits; no test
runs the new compiler's output for those six terms through the gate, and the refusal the test pinned has no test
left. The tatic suite is at 376 passed, 11 failed (18 before the oracle; the 7 gone are the two containment tests
and five that stopped at a path); 10 of the 11 are goldens, work pins, shape pins and pins of the curried route,
none a disagreement with the interpreter. tatic-wasm's suite passes (81), its first run on this tree.

The six crossed-width terms through the gate, and the solver's cost (2026-12-13, later; a spike, nothing landed: the
tree above on top of the lean expansion, as patch `docs/runs/2026-12-13/patches/k4-scan-hardened.patch`, cumulative
on the commit before this record and holding the earlier spikes too; hand terms `docs/runs/2026-12-13/k4-hand.tsv`;
runs `2026-12-13-k3-crossed5`, `2026-12-13-k4-a2-before2`, `2026-12-13-k4-a2-after`, `2026-12-13-k4-census-nofix`,
`2026-12-13-k4-census-after`, `2026-12-13-k4-unit2`, `2026-12-13-k4-mut1` to `-mut6`, `2026-12-13-k4-series2`,
`2026-12-13-k4-series3`, `2026-12-13-k4-tatic-suite`, `2026-12-13-k4-wasm-suite`). Before the spike the reading did
not cover any of the six: `closures` gave nothing, the compiler declined them, and the gate answered `NotCovered`
for a hand-made lowering by width. Under per-site forms the compiler builds all six and the gate accepts all six,
without the specialiser and with it. Without the specialiser each was run under wasmtime on 12 inputs against the
interpreter. Two are well typed (a partial application of a two-argument closure, an over-application of a
one-argument closure): they agree with the interpreter on every input, every closure call is entered, and they
cross widths at run time. One (two arities through one identity) is ill-typed, accepted and right, but only the
reading merges its two arities: no input crosses. Three are ill-typed, cross at run time, and their accepted code
is wrong: an `if` between closures of two arities returns a closure word where the interpreter fails (5 of 12
inputs), an over-application one argument short returns a number where it always fails, and a captured closure
called at another width returns a closure word on every input. With the specialiser the first three lose their
closures, the two wrong ones that were run are wrong in the same way, and the last becomes a two-argument fragment
that was not run. None of the three is installed: the JIT's type check declines each before the gate runs (the
last, with the specialiser, is stopped by the arity check), and by a reading of `jit.rs`, not a run, the sample
battery, which also runs before the gate, would decline them too. The gate already rests on the type check running
first (`PARKED.md`, "Closures of more than one arity in one module"), so no stated contract breaks; per-site forms
widen that reliance to this class. The spike's replacement of the six-case test asserts `Accepted` for all six,
the ill-typed ones included, which would pin the wrong acceptance if landed as it is. Not searched: a well-typed
term whose accepted code is wrong; a call with too many arguments is not among the six.

For the solver, in the same spike: a literal lambda as the argument of a self call is read by the solution (5
lines; the term was declined before and is accepted after; of the census probe's other 1868 rows none moves).
Seven unit tests of the scan pass, and six mutants of its rules each fail at least one; the saturated-call rule
and the cycle have no mutant of their own. Two over-applied calls of one head in one term read every leaf as one
parameter, where each call alone reads 3 and 2; the verdict and the answers do not change, and the work is 218579
against 41127 and 77275 for the two single-call terms. A key per call needs an identity the scan and the walk both
compute, which the scan, running first, does not have. The solver's cost is quadratic on a chain of lambdas that
each hand a parameter to the next: about 4.1 steps per level squared, since each pass moves a count one level and
is charged every edge, so a chain of 252 is read and one of 256 is not, where the walk alone charges about two
steps a level. On that family, and on a broad one of independent calls where the scan about doubles the steps,
the gate's own work budget is reached first (the chain is accepted at 64 levels and over budget at 128). Not
measured: how near any census row is to the reading's budget, and a term cheap for the gate but costly for the
scan. A worklist solver was not built. The suite under the tree is 388 passed, 10 failed, the ten names that
failed before less the replaced test (goldens, work and shape pins, tests of the curried route; messages not
compared); tatic-wasm 82 passed; `gate/tests/gate_reach.rs` is 1208 lines there, past the limit of 1000.

A search for a well-typed counterexample, and number marks in the reading (2026-12-13, last; two spikes on the tree
above, nothing landed: `docs/runs/2026-12-13/patches/m1-typed-fuzz.patch` and
`docs/runs/2026-12-13/patches/m3-kinds-in-the-reading.patch`, each applied after `k4-scan-hardened.patch`; runs
`2026-12-13-m1-templates4`, `2026-12-13-m1-genA-d-seed11`, `2026-12-13-m1-genB-p-seed12`,
`2026-12-13-m1-genC-d-seed13-fuel4`, `2026-12-13-m1-genD-d-seed14`, `2026-12-13-m1-control1`,
`2026-12-13-m1-mutant1-gen` to `-mutant4-gen`, `2026-12-13-m1v-seed14`, `2026-12-13-m3-k3-base2`,
`2026-12-13-m3-k3-snp`, `2026-12-13-m3-census-base`, `2026-12-13-m3-census-snp`, `2026-12-13-m3-final-suite2`,
`2026-12-13-v3-census-snp`, `2026-12-13-v3-census-x`, `2026-12-13-v3-fuzz-11` to `-13`, `-21`, `-22`,
`2026-12-13-v3-mut1` to `-mut3`). The search found no well-typed term that the gate accepts and whose code is
wrong; that is "none found", not "none exists". Two generators made the terms: 3312 templates (23 kinds of call
site against 12 ways of writing a closure of type Int to Int to Int, for each of two closures) and a type-directed
random one (closures in an `if`, in a let, as a parameter, a capture, the result of a `Rec`, partial and
over-application; entry arity 1 or 2). About 62700 terms, distinct within each run, passed `typing::well_typed`, the check `jit.rs`
runs before the gate. The gate accepted about 40900 without the specialiser and about 17000 with it (by the rerun
of one seed, about 0.16% of these are one term counted by two workers; an inference from equal distinct counts),
and each that was run agreed with the interpreter on every input of a battery (14 inputs at arity 1, 64 at
arity 2; about 1.6 million comparisons). A fragment whose arity the specialiser changed was not run (not
counted), and most of the terms accepted with the specialiser are its rewrites, with fewer closures. Crossing was measured,
not assumed: the containment oracle's own run of the term the gate saw (a trace of the source, not of the
compiled code) names the lambdas that enter each call site, and a site counts when two of them differ in
nesting or in count (every one seen differed in nesting). Without the specialiser 10970 accepted terms had such a site (28756 sites); with it 4674 (13201 sites).
No verdict was `Rejected` and the oracle found no violation. The harness can fail: with the type filter off it
reports the three wrong terms above (two of three with the specialiser, where the third is not run), and of
four faults planted in the solver it finds three (in 1364 of 2563 accepted terms, 312 of 2424, and a single
term of 2420). The fourth, the per-hop width check switched off, changes nothing
(one run of 3000 terms): at every accepted crossing site all callees have count 1, so the search does not
exercise the per-hop check. The likely reason, an inference with no instrument behind it, is that the scan's
meet turns a mixed class into 1. A
verifier's rerun of one seed reproduced the distinct-term and crossing counts, and about 50 hand terms of its own
found nothing; it did not rerun the other seeds or the planted faults. Not covered: terms the compiler or the
gate declines (a `Rec` that returns itself through an over-applying lambda is declined on both routes), entry
arity above 2, inputs outside the battery, terms over 6000 bytes, the roughly 6% the gate's work budget refuses,
and the engine end to end with its sample battery.

The second spike makes the reading refuse the three wrong terms itself. Their cause is not a crossing of
nestings: every count in them is 1, so each call is a legal partial application and the per-hop check passes.
What is wrong is the kind of a result, which nothing asked: the reading's classes record where closures are born,
and the places the evaluator reads a number (an operand, an `if` condition, the entry's result) were walked and
their class dropped. The spike marks those places, and the births of numbers (a literal, an arithmetic result,
the entry's parameters), on the classes the walk already builds, and after the fixpoint and the per-hop check
the reading gives nothing when a class holds a lambda's birth and a number mark. It is about 30 lines beside
about 25 of spike switches, adds no kernel work, and calls nothing of the typing module. Without the specialiser
the gate accepts the two well-typed crossed terms and answers `NotCovered` for the other four; with it, the
ill-typed term that was right is rewritten to typed code without closures and accepted, and the captured-closure
term is again a two-argument fragment that was not run. Over the probe's 1870 rows 20 move from `Accepted` to
declined, all hand shapes: `typing::well_typed` is false for exactly those 20 and true for the other 18 shapes,
none of the 1806 census rows moves, and the 1849 rows accepted in both agree in every column (gate work
148266802 in both). So "no row moves" holds for typed rows only, and cannot hold for a rule that refuses these
terms. On untyped random terms (no `Rec`, two parameters at most, depth 4 at most, fragments of arity 1) and
about 70 hand terms, the spike's runs and a verifier's found none that is ill-typed, accepted and wrong; in the
verifier's five seeds 4911 terms whose code was wrong were all refused. Only fragments of arity 1 were gated;
the compiled fragments of other arity, about as many, were not. The marks on sinks alone are not enough:
one term stayed accepted and wrong, where a called class holds a closure and the literal 1 and the code calls
the number as a record, which does not trap; the number births close it. The rule is not the type check. It
accepts ill-typed terms that call a number, where the table is empty and the code traps as the interpreter
fails (seen on input grids only; the lowering was not read for why). It refuses a typed term whose closure sits
in a dead branch behind a constant condition (4 of about 8900 typed random terms: 1 in the spike's seeds, 3 in
the verifier's), and, of the 2839 gated ill-typed random terms whose code agreed on the grid in the verifier's
seeds, 1060 (one function used at a number and at a closure, for one; the other 1779 are accepted). Each part
of the rule has a test that fails without it by the spike's flag mutants, which were not rerun; the verifier's
three source mutants cover the whole check and the operand sink. Because
the compiler shares the reading, these terms are now declined by the compiler and no longer by the type check:
four tests that expect the old order fail, and the suite is 389 passed, 14 failed against 388 and 10. Not
proved: that every move of a value is a join the walk makes (`jit/shape.rs` was not audited), on which the
argument for the rule rests. Not run: accepted fragments of arity other than 1 that the specialiser rewrote.
Considered and not built: a shape solved by the scan (the scan does not follow a head chosen by an `if` or a
capture, so it would need the walk's flows and comes to the same rule); refusing any site that closures of two
nestings reach (it misses the three wrong terms, whose counts are all 1, and refuses the two right ones); and a
stronger kernel statement (a closure word is a bare integer there, so it needs a tag or a typing predicate).

The number marks audited, changed-arity fragments run, number-called heads, and a worklist solver (2026-12-13,
after the two spikes above; four spikes on the tree with the number marks, nothing landed, each checked by a
verifier, which for the number-called heads ran 17 new terms and re-read the recorded runs for the rest: `docs/runs/2026-12-13/patches/o1-walk-joins-audit.patch`, `o4-number-called-heads.patch` and
`o5-worklist-solver.patch` beside it, each applied after `k4-scan-hardened.patch` and
`m3-kinds-in-the-reading.patch`, and `o3-changed-arity-fragments.patch`, applied after those two and
`m1-typed-fuzz.patch`; hand terms `docs/runs/2026-12-13/o3v-terms.txt`, `docs/runs/2026-12-13/o4-terms.txt`,
`docs/runs/2026-12-13/o4v-terms.txt`, `docs/runs/2026-12-13/o5v-hand.tsv`; runs `2026-12-13-o1-table2`, `2026-12-13-o1-tb-x`, `-snpR`, `-snpC`, `-snpO`, `-sp`, `-sn`, `-np`,
`2026-12-13-o1-fz-s1`, `-s2`, `-s3b`, `-s4`, `2026-12-13-o1-fzv-x`, `2026-12-13-o1-te-default`,
`2026-12-13-o1-te-sn`, `2026-12-13-o1v-table`, `2026-12-13-o1v-rows1`, `2026-12-13-o1v-rows-x`,
`2026-12-13-o1v-rows-np`, `2026-12-13-o1v-fz-s12d1`, `2026-12-13-o3-hand2`, `2026-12-13-o3-m3-r0-s1` to `-s102`,
`2026-12-13-o3-m3-r60-s1` to `-s102`, `2026-12-13-o3-m3f-r0-s1`, `2026-12-13-o3-m3f-r60-s1`, `2026-12-13-o3-m1-ret-s41b`, `2026-12-13-o3-m1-mix-s43b`,
`2026-12-13-o3v-m3-r0-s101`, `2026-12-13-o3v-m3-r60-s1`, `2026-12-13-o3v-build-plant`, `2026-12-13-o4-all-snp`,
`2026-12-13-o4-all-x`, `2026-12-13-o4-all-sn`, `2026-12-13-o4-suite-snp`, `2026-12-13-o4-suite2-snhp`,
`2026-12-13-o4-census-snp`, `2026-12-13-o4-census-snhp`, `2026-12-13-o4-fuzz-snp-1` to `-3`,
`2026-12-13-o4-fuzz-snhp-1` to `-3`, `2026-12-13-o4v-terms2-snp`, `2026-12-13-o5-base-series`,
`2026-12-13-o5-base-probe`, `2026-12-13-o5-new-probe`, `2026-12-13-o5-new-series4`,
`2026-12-13-o5-new-series-big2` (killed at 21900 levels, its rows to 21800 intact), `2026-12-13-o5-fuzz-s1` to
`-s3`, `2026-12-13-o5-mut-m1-3`, `2026-12-13-o5-mut-m2` to `-m9`,
`2026-12-13-o5v-series`, `2026-12-13-o5v-series-big`, `2026-12-13-o5v-probe2`). None of the first three found a term
that the gate accepts with the number marks on and whose code is wrong; the fourth is about cost.

The audit read the premise the marks rest on, that every move of a value is a join the walk makes, against the
code: the 7 term constructors, the 8 operators (one arm, no operator passes a closure on) and the 9 shapes of
`jit/shape.rs#classify`. The walk has an arm per shape and no wildcard, and each shape is either joined or
declined (a literal, operator or `if` in head position; a `Rec`'s own binder used other than in a saturated self
call; a `Rec` value the scan does not keep whole); none is neither. This is an argument from the code and from
tests, not a proof, and `shape.rs`'s `free_vars` and `peel` were used, not audited (they are below). A table of 128 hand terms and
80000 untyped random terms with `Rec`, lambdas of up to three parameters, partial and over-application (four
seeds; 32822 compiled, 10203 with a `Rec`; entry arity 1) had none accepted and wrong; a verifier's 75 further
terms and 12000 random terms one level deeper had none. Each mark is needed but one: with the check off 86 routes
of the table are accepted and wrong (1840 terms of the first seed), with the operand sinks off 71, the entry
result's sink off 6, the number births off 4, the entry parameters' births off 2; with the `if` condition's sink
off none, since the compiler and the gate's parser already decline a condition that is not a comparison. Two
things qualify it. A call whose head class holds a number and no lambda is not refused (below). And the check is
not a type check: it refuses a typed
term whose closure sits behind a constant condition (3 of the 32822) and one function used at a number and at a
closure. On the route with the specialiser some terms the reading declines as given are rewritten and then
accepted, and agreed on the grid. A further qualification, that the reading did not itself require the entry to
be closed, no longer holds (below).

A fragment whose arity the specialiser changed (the rewrite's lambda chain is longer than the source's, after a
let is inlined) was run for the first time, against the rewrite applied to all its arguments and against the
source applied one argument at a time. Of 5274 such fragments (3388 from untyped random terms in five seeds, 2919
of them from runs where 60% of the entries return closures; 1886 from the typed generator in two seeds) and 60 hand terms, none
accepted with the marks on disagreed with either reference; with the marks off 850 were accepted and wrong (the report says
ill-typed of 304 of them and not of the other 546), and the marks refuse every one. The engine installed the 1597 typed ones of the typed generator's and
agreed (its reference is the source's, so that adds the install path, not a third reference). The marks do not
refuse every ill-typed fragment here: 664 ill-typed changed-arity fragments stayed accepted in the untyped runs,
and in the one seed counted most of them agree only because both sides fail on every input (7 of 11, and 121 of
139). The engine does not install those: it checks the source's type at the fragment's arity first. So for this
family the marks refuse the wrong ones seen and the type check is still what keeps the rest out; an engine run
without the type check was not made here (it is below). A verifier's rerun of two seeds gave the same counts, a planted error in
the source reference alone was reported, and its 12 further terms found nothing.

A call of a number is sound to leave to the trap, by construction and not by layout. The call site pushes the
head's two halves and calls through the table of the site's class, with no load or check on the head
(`jit/lower_wat.rs`); a class with no lambda prints as a table of size 1 with no element (tatic-wasm
`print.rs#print_tables`), so every index traps, and tables are one per class, so a class with members never
shares it. The kernel's statement gives both sides the same answer at such a site. What is not proved there is
that the interpreter fails, which is the reading's completeness again. Of 45 hand terms on three routes over 328
inputs (closure words of live records among them) and a verifier's 17 over 2074, none accepted disagreed, which cannot
show a hit, since a class of numbers alone has no member to hit; the runs with the check off show where the
danger is. A
number runs real code only when its class also holds a lambda, which the number births refuse: with the check
off 24 term-routes are accepted and wrong, with the entry parameters' births off 8. Refusing number-called heads
as well moves no row of the probe's 1870 (gate work equal) and refuses 372 ill-typed random terms, none wrong; it
fails 20 more tests (34 against 14), among them typed terms with a call in dead code and the fixtures that call
an entry's closure parameter. So it buys no soundness the marks do not give.

The solver of the scan's use counts as a worklist over reverse edges reaches the same fixpoint: its values
equalled the pass-until-stable solver's node for node on 11187 readings of the probe's rows, 11077 readings of
12000 random terms and 3000 random graphs, and no column of the 1870 rows moved. On the chain of passes-on its
steps are 8 per level where they were about 4 per level squared (259080 to 2040 at 253 levels); the longest
chain read goes from 253 to at least 21800 (by arithmetic on the budget the limit is near 21842; 21900 did not finish, for a
cost that is not in the solver's charged steps: the uncharged walk of `free_vars`, below). The breadth family is unchanged, and over the probe's rows the
solver's steps fall by 26% and the reading's by 6% (499 small rows cost a little more, for the reverse edges).
Its worst case is 3 steps per node and edge, met by a hand-built graph. The function grows from 17 lines to 26;
nine mutants each fail a test, four of them (the budget check, the over-application count, a lambda
used as a value, the self-call fix) one test only. A verifier's own mutant failed five tests, and
its series gave 6 steps fewer than the spike's table at six sizes, cause not found. Counts are charged steps;
nothing was timed.

The engine without the type check, an open entry refused, `shape.rs` audited, and the uncharged walk of `free_vars`
(2026-12-13, after the four spikes above; four more, each checked by a verifier. One landed, on the landed tree: the
reading refuses an open entry. The other three are spikes on the tree with the number marks, not landed:
`docs/runs/2026-12-13/patches/q1-engine-without-the-type-check.patch`, applied after `k4-scan-hardened.patch`,
`m3-kinds-in-the-reading.patch`, `m1-typed-fuzz.patch` and `o3-changed-arity-fragments.patch`;
`q3-shape-audit.patch`, after the first two; `q4-free-indices-memo.patch`, after the first two and
`o5-worklist-solver.patch`. The verifier's hand terms are `docs/runs/2026-12-13/q1v-terms.txt`,
`docs/runs/2026-12-13/q1v-terms2.txt` and `docs/runs/2026-12-13/q1v-terms3.txt`. Runs `2026-12-13-q1-hand3`,
`2026-12-13-q1-hand-x`, `2026-12-13-q1-hand-o4`, `2026-12-13-q1-m3-r0-s1`, `-s2`, `-s3`, `-s101`, `-s102`,
`2026-12-13-q1-m3-r60-s1`, `-s2`, `-s3`, `-s101`, `-s102`, `2026-12-13-q1-m1-r100-s41b`, `2026-12-13-q1-m1-r50-s43`,
`2026-12-13-q1-m1-r100-s45`, `2026-12-13-q1-m1-r0-s44` (stopped at 160 terms, its tally to there used),
`2026-12-13-q1v-terms`, `2026-12-13-q1v-terms2`, `2026-12-13-q1v-terms3`, `2026-12-13-q1v-hand3`,
`2026-12-13-q1v-m3-r60-s1`, `2026-12-13-q1v-m1-r50-s43`, `2026-12-13-q2-build-probe`, `2026-12-13-q2-red`,
`2026-12-13-q2-suite-before`, `2026-12-13-q2-suite-after`, `2026-12-13-q2-replay-before`,
`2026-12-13-q2-replay-after` (stopped in its second part, its first complete), `2026-12-13-q2-replay-after-pipe`,
`2026-12-13-q2v-mutant-build`, `2026-12-13-q2v-suite`, `2026-12-13-q3-base-suite`, `2026-12-13-q3-base-pipe`,
`2026-12-13-q3-m1-suite` to `-m13-suite`, `2026-12-13-q3-m1-pipe` to `-m13-pipe`, `2026-12-13-q3-m7-h2`,
`2026-12-13-q3-m8-h2`, `2026-12-13-q3-m12-h2`, `2026-12-13-q3-split1`, `2026-12-13-q3v-diff-seed1`,
`2026-12-13-q3v-diff-seed777`, `2026-12-13-q3v-split-new`, `2026-12-13-q3v-m14-suite` to `-m17-suite`,
`2026-12-13-q3v-m14-pipe` to `-m17-pipe`, `2026-12-13-q4-s1` to `-s4`, `2026-12-13-q4-b7` to `-b9`,
`2026-12-13-q4-f1` to `-f3`, `2026-12-13-q4-n-new-nest` (killed at 100000 binders, its rows to 32000 intact),
`2026-12-13-q4-n-old-capall`, `2026-12-13-q4-n-new-capall`, `2026-12-13-q4-p1`, `2026-12-13-q4-g2` to `-g4`,
`2026-12-13-q4-pr-base`, `2026-12-13-q4-pr-new`, `2026-12-13-q4-suite`, `2026-12-13-q4-suite-base`,
`2026-12-13-q4-final-chain`, `2026-12-13-q4-final-nest`, `2026-12-13-q4v-mut1`, `2026-12-13-q4v-mut2`; the suite
runs of the two spike trees, the mutant runs and `2026-12-13-q2-red` exit 101 by design, for planted faults, the
spike trees' 12 known failures or the test written first). Wall times below are rough: four spikes shared the
machine. The counts repeat exactly.

With the marks on, the engine installed no wrong fragment when its type check was taken out. The spike skips
`typing::well_typed` in `JitEngine::try_install` and ignores the sample verify's verdict, then runs every installed
fragment on its grid through `JitEngine::apply` against the interpreter on the source. It installed 2732 and 2066
ill-typed fragments (counted per term and route) from untyped random terms without `Rec` (five seeds each, 13013 and
12938 terms; in the second set 60% of the entries return closures), 28 from 134 hand terms and 96 from the 62 hand
terms of the number-called heads with 58 of the 134 again. None gave a value where the interpreter gave another value or failed, and none failed
where the interpreter gave a value. 664 of them are changed-arity fragments, the count above. Of the 4798 from random
terms, 4613 agree only because both sides fail on every input, each time the engine's trap against the
interpreter's "not a function": a number called. The other 185 agree on a value: ill-typed code that never runs, or a
term that evaluates and that the one-type-per-name check refuses (a let-bound identity used at a number and at a
closure, once the specialiser has inlined it). The harness sees the fault when it is there: with the marks off about
10600 fragments from the random terms are installed and wrong, all a value where the interpreter fails, and with
the marks off and the sample verify on, 10 fragments of 5 terms that return a closure on some inputs only are still
installed and wrong. The typed generator's 406 installed fragments agree (760 terms, so a small control). The
verifier's 57 terms (50 ill-typed, 7 typed controls) gave no difference with the marks on (the reading declines 34
of them, 22 of which the engine installs wrong with the marks off) and its reruns of three runs gave the same tallies; it did not rebuild the
exe. So on these families the marks, not the type check, keep a wrong fragment out, and the type check also keeps
out some right ones. This is an inference from finite grids, entries called at the fragment's arity, random terms
without `Rec` or self-application, and agreement that counts two failures as equal; it is not a proof. The marks are
not landed, so the landed engine still needs the check; without it `prove_install`'s `WellTyped` argument and the note
in `verify/typing.rs` would have to rest on the marks.

The reading now refuses an open entry (landed). Before, `reach.rs#closures` read all five hand-built open entries (a
free variable as an operand, as a call head, as the bare value, passed to a known lambda, captured by a nested
lambda) and only the compiler declined them, since it builds the entry with no captures; two forged modules for
them were rejected by the width check. One line in `reach.rs#read`, after the entry is added, gives `None` when the
entry has a capture. The lib suite goes from 366 passed and the new test failing to 367 passed, and the census
replay is byte for byte the same on both routes (1806 rows; gate work 811,988,856 as given and 174,564,558 through the
specialiser). The verifier took the line out and the test failed; its 8 further open entries (a `Rec` entry, an
entry that is not a lambda, an index past three binders) are refused with the line and read without it, and its 14
closed ones are read either way. Not shown: a forged open-entry module with a matching record through the gate.

`jit/shape.rs` has no bug that these checks see. Its `free_vars`, `peel`, `peel_at`, `classify` and
`match_self_call` were compared on every distinct subterm with three references written in the test and calling
none of them (the textbook free variables of a de Bruijn term, a named syntax tree with its own conversion, and a
classifier on the application spine): no mismatch over the 41 corpus terms, the 1806 census rows (155757 subterms),
25000 random terms and 19 hand terms with hand-computed captures, nor in the verifier's rerun and its 37500 terms
of a new seed. The references share the convention (a `Rec`'s own binder above its parameters, the last parameter
at 0), which rests on the 384 accepted probe terms agreeing with the interpreter. Seventeen planted faults say what
the gate does and does not see. A fault in `free_vars` fails closed in all five tried: each reader resolves a
variable with its own arithmetic and looks it up by value in the capture list, so a wrong list ends in no build or
`NotCovered`, never in an accepted wrong module. A capture order changed everywhere and a `peel` that stops early
are harmless (a prefix of a lambda chain is a valid reading). A fault in `classify`, `match_self_call` or `peel` that
the builder and the reading share is not seen by the gate: with any variable taken for the self call, or a `Rec`
with no binder peeled, one hand term each is accepted and wrong; with a self call's arguments reversed 56 of 491
probe terms are (`gcd` among them), and with the arity one too high 199 are. In every one of those `try_compile`
stops the module before the gate, by its translation validation (`verify/decompile.rs`) or `ir::check`, and a fault
on one side alone the gate rejects (the walk or the pairing) or declines. So for those three functions the gate
leans on the translation validation and `ir::check`, which are not part of it. Three of the faults fail no existing
test (a `peel_at` that takes a count past the chain, which no caller is seen to ask for, the `Rec` with no binder,
and the early stop in `peel`).

The slow step past 21800 levels is `free_vars`, not the solver. `Slots::add` calls it once per lambda occurrence,
and it walks the lambda's whole body with no charge: a chain of d nested lambdas costs 1.5 d^2 + 11.5 d + 24 node
visits exactly (6,023,024 at 2000, 384,184,024 at 16000), about 99% or more of the reading's time from 1000 levels
up (92% at 500; 626 s of 632 s at 16000). The step budget does stop the walk at 21900, after 99.98% of that work, since the outermost levels
cost most and come first; that the earlier run seemed to hang there is the series' sum, by arithmetic and not
rerun. A second walk is also uncharged and quadratic: a lambda of d binders read one parameter at a time has its
whole chain counted at every level (d^2 steps, 728 s at 32000). The spike memoizes the free indices per node and
charges for a set's elements beyond one per child, and has `peel_at` take the first binders only (about 45 lines,
in the reading and `shape.rs`). Then the chain of 16000 reads in about 0.2 s, 21900 is declined in 0.3 s and the
lambda of 130000 binders reads in 2.6 s. No column of the probe's 1870 rows moves but the step count (221,001 to
235,882, the charge for captures beyond one), the longest chain read drops from at least 21800 to 20162, and a
synthetic family in which every level captures every parameter is declined from about 500 levels. The spike tree's
12 failing tests are the same before and after, and each cost test fails with its fix reverted. The verifier got the
same counts, found seven more deep families linear in the reading or declined at its budget, and noted that the replay ran an earlier build
than the final tree. Not fixed: `gate.rs` (three sites) and `jit/compile.rs` (one) call the same `free_vars`. The
compiler declines a tree over `MAX_TREE_NODES` (16384) before any reading, so a chain there has at most about 5460
levels, and the 600 s case needs a direct call of the reading; but at 5000 levels compile and gate still take 29 s
and 97 s, to answer `NotCovered` at the work cap. What bounds the cost is that tree cap; the census, which nests
binders 23 deep at most, only shows that the terms seen so far are far below it. The landed reading calls `free_vars` the same way (read, not timed).

Left open: a step budget that literal-dense terms outgrow, a duplication policy for the distribute step (kept parked
by decision j1, with a sharper trigger), and the cost of the curry's identity (`PARKED.md`, three entries); one census term is still `NotCovered` at the production cap (a tower of `add`s on
a parameter, `Accepted` at 2^23; `PARKED.md`, "A gate budget of 2^25"). The census is mostly fuzz terms, dense in literals, so
the share on other programs is not known.
