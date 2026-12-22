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
`I (\..)` of its own (`PARKED.md`, "Curry declines a base its replay cannot reach"; since S3, 2026-12-16, "The Rec expansion declines a base that holds its eta redex"). A canonical form applied by the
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
not shown in general). `PARKED.md`, "The curry's identity is a call the gate proves", held the cost (the entry was deleted with the identity at S3, 2026-12-16).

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
repeats; the code that reads the solution clamps it against the value's own chain (a `Rec` kept its whole chain or
the term was not read, until 2026-12-16: the paragraph on the `Rec` decline below); and the value 1 stands both for a call with one argument and for any other use. A first cut that merged the flows as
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
binders 23 deep at most, only shows that the terms seen so far are far below it. The landed reading called `free_vars` the same way (read, not timed); it takes its captures from `free_indices` since 2026-12-14 (below).

The memo and the hand tests landed (2026-12-14, commit `d8f0cb7f` on the landed tree: t1 is the memo of q4, t2 the
hand tests that q3 found missing, t4 the gate-level test of q2's open entry; each was built on its own worktree at
`f01d9d57` and checked by a verifier). The lib suite there went from 367 passed to 371 with the memo's four tests
(runs `2026-12-14-r-t1-memo-lib-before`, `-lib-final`, `2026-12-14-r-t1v-lib`) and, on the other worktree, from 367
passed, 13 ignored to 370 with the two hand tests and the open-entry test (`2026-12-14-r-t24-tests-final-suite`,
`2026-12-14-rv-t24-suite`); `bash scripts/check/all.sh` read `all: ok` on both. The landed tree has 375 passed: that
count is from a bare `cargo test` run, not recorded; of the two recorded runs of the landing, `2026-12-14-r-land-lib` did not compile (one error,
fixed) and `2026-12-14-r-land-lib2` (exit 101) read 374 passed and 1 failed, the added test before its count was pinned (below).

t1, the memo. `jit/shape.rs#free_indices` returns the indices free in a term as a list, memoized by hash: one merge
per distinct node, a charge of the child sets' elements beyond one per child, and `None` past a limit.
`gate/reach.rs#Slots::add` takes a lambda's captures from it (the indices at or past its binders and its self binder,
rebased), charges the captures beyond one against the walk budget a second time, and a test build asserts the list
equals `free_vars`'s while the memo holds at most 2000 terms. A chain of d nested lambdas read before with 1.5 d^2 +
11.5 d + 24 node visits of `free_vars` (1,511,524 at d = 1000, 24,046,024 at 4000, 384,184,024 at 16000, 280 s, run
`2026-12-14-r-t1-memo-chain16000-before`; the first two rows have no saved raw output and are fitted by the formula)
and 32010 steps at 16000. After, the reading merges 2d + 13 terms in 3d + 14 steps and makes no `free_vars` visit:
2013 terms and 3014 steps at 1000, 8013 and 12014 at 4000, 32013 and 48014 at 16000 (about 0.1 s, shared machine),
43813 and 65714 at 21900 (the verifier's run `2026-12-14-r-t1v-counts` reproduced them). On this tree the longest
chain read is bounded by the walk budget, not by the solver: the verifier measured `closures()` as `Some` at d = 100,
253, 254, 260, 400, 2000, 5000, 20000 and 87000 and `None` at 90000 (`2026-12-14-r-t1v-clos`, `-clos2`; 3d + 14 =
261,014 at 87000 against `WALK_STEPS` of 2^18 = 262,144). The 253-level limit quoted above belongs to the
spike tree's scan solver (k4, m3); the landed tree has no such solver, and its chain limit is the walk budget. The compiler declines a tree over `MAX_TREE_NODES` before any reading, so a
chain that deep reaches the reading only by a direct call. The census replay (`census-fr.tsv`, 1806 rows) is
byte-identical before and after on both routes (plain 1667 `Accepted`, 135 `NotCovered`, 4 `NotCompiled`; pipeline
1805 and 1; runs `2026-12-14-r-t1-memo-rq-before-plain`, `-rq-before-pipe`, `-rr-after-plain`, `-rr-after-pipe`; the
verifier compared the saved files and did not rerun the replay). One behaviour moves on purpose: a family in which
lambda i captures i variables (the innermost body uses every parameter) was read at any depth before and is now read
at d = 100 (20,303 steps) and declined at 400 to 4000, in milliseconds, since the captures are charged; no census row
moves.

What the tests pin, by planted faults (the verifier's runs `2026-12-14-r-t1v-mutA` to `-mutD`). The unit test of
`free_indices` fails `i >= n` changed to `i > n`, which the chain and capture tests do not see; the chain test fails
with the memo's insert removed; the capture test fails with both charges removed. With only `Slots::add`'s own charge
removed all four tests passed (the merge's own charge already declines a chain at d = 1000), so a fifth test was added
after the verifier, `a_lambda_occurrence_is_charged_for_the_captures_it_holds`: an exact count of 9 steps, 6 with that
charge removed (checked by mutation by the implementer, not recorded). `a_lambda_of_many_binders_is_peeled_once` pins `peel`, which this change does not
touch, and cannot fail for it.

A different defect found on the way, not fixed: `peel`, and `classify`'s peel of a call's root, count a lambda's whole
chain once per occurrence of the lambda, uncharged. A closed lambda of k binders doubled n times through `(add t t)`
looks at k times 2^n binders: k = 1000, n = 10 gave 1,025,026 binders for 3071 steps, n = 13 gave 8,200,194 for 24,575,
n = 16 gave 65,601,538 for 196,607; k = 4000, n = 13 gave 32,776,194 for 24,575 (direct runs of the implementer, not
recorded; the verifier read the code, found it plausible and did not rerun them). A lambda of d binders read once is
linear (4d + 9 steps of `peel_abs` for d = 250 to 16000), so the quadratic of the earlier round's `peel_at` does not
exist on the landed tree. Bounded only by `WALK_STEPS` times k (`PARKED.md`, "Peel's uncharged work on a shared long
chain"). Still uncharged and quadratic on a chain, untouched: the three `free_vars` calls in `gate.rs` and the one in
`jit/compile.rs` (the earlier round's 29 s and 97 s at 5000 levels).

t2, hand tests of `peel` and `match_self_call` (`jit/shape.rs`, inline). Faults planted one at a time in `shape.rs`,
each run over the whole lib suite (`2026-12-14-r-t24-tests-mut-p1` to `-m8`): `peel` with no guard that a `Rec` has a
binder (a `Rec` of a literal peels), `match_self_call` taking a head `Var(i)` with `i >= self_idx`, and its loop over
`0..arity.max(1)` fail no test but the new ones (the verifier reran the first two: 369 passed and 1 failed each, the
new test only). A partial application accepted as a self call fails the new test and two older ones (3 failed, the
verifier reran it); a rise in arity of one fails 208 older tests and `peel` stopping at a chain of two fails 30. A
`peel_abs` that stops before a lambda whose body is a `Rec` aborts the whole suite with `STATUS_STACK_OVERFLOW`
(exit -1073741571, cause not diagnosed), so no older test is named for it, and the targeted run
(`2026-12-14-r-t24-tests-mut-p3-targeted`) fails the new `peel` test. The verifier did not rerun the rows for the
stop at two, the stack overflow, the arity, the over-application, the self head, the argument order and the loop bound.
`peel_at` does not exist on the landed tree (only in `q3-shape-audit.patch`), so the fault the earlier round named
for it cannot be planted here and has no test.

t4, a forged open entry. `a_module_forged_for_an_open_entry_is_never_accepted` (`gate/tests/gate_reach.rs`) takes the
checked module of a closed twin, replaces its entry's registry source by an open term (a free variable in the body, as
a call head, in a capture, under a `Rec`) and asserts the verdict is not `Accepted`; each twin is first gated unforged
and must be `Accepted`. With the reading's open-entry line present all four are `NotCovered`. With the line removed
(`2026-12-14-r-t24-tests-noq2-suite`) the new test still passes and only `an_open_entry_is_not_read` fails (369 passed
and 1 failed; the verifier reran it, `2026-12-14-rv-t24-noq2`): the four are then `Rejected` at the pairing layer
(the registry's record width against the source's, or its terms against the gate's numbering of the lambda
occurrences). So the test pins the verdict for forgeries from structurally different twins, not the layer, and not the
refusal of a forged fragment whose records, widths and registry match the open term's, which was not tried.

The untyped `Rec` fuzz through the engine, t3 (2026-12-14, a spike, not landed: `docs/runs/2026-12-14/patches/t3-untyped-rec-fuzz.patch`,
applied after `k4-scan-hardened.patch`, `m3-kinds-in-the-reading.patch`, `m1-typed-fuzz.patch`,
`o3-changed-arity-fragments.patch` and `q1-engine-without-the-type-check.patch`; hand terms
`docs/runs/2026-12-14/t3-terms.txt` (48) and the verifier's `docs/runs/2026-12-14/t3v-terms.txt` (24); runs
`2026-12-14-r-t3-fuzz-hand1` to `-hand3`, `-gen-probe1`, `-gen-probe2`, `-gen-s11` to `-gen-s13`, `-gen-s21` to
`-gen-s23`, `2026-12-14-r-t3-fuzz-v-gen-s31`, `-v-gen-s32`, `-v-hand`, `-v-hand3`). The harness is q1's with the type
check and the sample verify's verdict off, a generator of untyped terms that each contain a `Rec` (depth 1 to 4,
8 operators, a `Rec` of 0 to 3 binders applied, passed, returned, let-bound or an operand, self calls with too few or
too many arguments, numbers called), a fuel bound on both sides (interpreter 20,000 steps, wasm 4,000,000, a one-sided
run again at 40 times) and a count of the interpreter's `Rec` unrollings. With the number marks on, over 120,000 terms
(six seeds of 20,000; seeds 11 to 13 ran before a retry for engine stack overflows was added, seeds 21 to 23 with it),
9,534 ill-typed fragments with a `Rec` (term by route, 5,338 distinct sources; 3,408 direct, 6,126 through the pipeline)
were installed and run on their whole grid through `JitEngine::apply` against the interpreter: none differed, in any
of the three kinds (value against value, value against failure, failure against value), and no tuple ran out of fuel
on one side only. Their outcomes: 6,987 agree only because both sides fail on every tuple (any engine trap against any
interpreter failure counts as agreement, the rule of `verify` itself), 2,259 agree on a value, 230 are unresolved
(interpreter out of 20,000 steps and, in seeds 21 to 23, still out at 800,000, with the engine out of wasm stack: a
bound, not a proof of divergence), 58 run out of fuel on both sides on every tuple. With the marks off the same seeds
install 23,846 such fragments and 12,389 differ, all with the engine returning a value where the interpreter fails, so
the harness can find a wrong install in this family; 22,864 typed fragments with the marks on, none differing, run
as a control. An inference from finite runs of one grammar, not a proof. The verifier recomputed every count from the
six raw logs, ran two new seeds of 6,000 (936 ill-typed installs with the marks on, none differing; 1,242 differing
with the marks off) and 24 terms of its own, and read the harness: the typed and ill-typed split is the engine's own
`well_typed` call, and an engine out-of-fuel is told from a trap by the trap's kind.

Limits the verifier found, as the result should be read. (1) The engine ran compiled `Rec` code to a value on far
fewer fragments than the headline: the interpreter unrolled a `Rec` on 7,634 of the 9,534, but only 721 (20 direct,
701 pipeline) also have a tuple on which both sides return the same value after the `Rec` ran, and all 721 still hold
a `Rec` in the compiled term; in about 6,900 the interpreter ran the `Rec` and then failed, and whether the engine
entered the body before it trapped was not measured. (2) 76% (7,275 of 9,534) of the ill-typed fragments with the marks on are
both-fail-only, unresolved or out of fuel on both sides, which is the weakest agreement; only 2,259 (24%) agree on a value. (3) The control shows only the engine-value,
interpreter-failure kind of difference; the other two kinds have no planted-fault control. (4) The unresolved
fragments hide a difference that depends on divergence by construction. (5) The report listed one hand term, `h13`,
both as installed and as declined; the per-term table is the authority. (6) Seeds 11 to 13 lack the stack-overflow
retry. (7) The check was run only with the type check off (q1's switches), never the normal engine, so "the type check
is redundant given the marks" is an inference from none differing in 9,534. Not covered: a `Rec` of four or more
binders, mutual recursion beyond nesting, inputs outside -3 to 1000, and an entry of arity above 2 except through
returned lambdas. Hand terms: of the 48, five ill-typed install per route with the marks on and all agree (the rest
are declined by the reading, which is the marks working); with the marks off 13 differ (6 direct, 7 pipeline). One
unrelated finding, not soundness: the curry's expansion of a `Rec` raises `builder_bug` `BadTrace` ("rec arity differs
from the binder count", "replay does not end at the claimed term") in 4,545 pipeline-route compiles of the 120,000
terms with the marks on (4,445 with them off) and never on the direct route, for a `Rec` whose body is a `Rec` with
more than one binder, or a multi-binder `Rec` in a `let` or an operand; some of those terms are well typed. The
checker rejects the trace before anything is installed (a panic in a debug build, `Decline::Bug` in release
behaviour). The pipeline here uses `specialise::expand_recs` (k4-scan-hardened, the curry without the `I`), so whether the landed
tree's `Rec` expansion (`expand`) has the same fault was not checked then (it has the first of the two, fixed 2026-12-15: the paragraph on the entry gates before S3, below). The spike's four non-test edits
(a step budget and a `Rec` counter in the interpreter, wasm fuel in `JitEngine`, a no-panic switch for `builder_bug`)
are scaffolding.

Captures from the reading, s1 (2026-12-14, a spike, not landed:
`docs/runs/2026-12-14/patches/s1-captures-from-the-reading.patch`, applied after `k4-scan-hardened.patch`,
`m3-kinds-in-the-reading.patch`, `o5-worklist-solver.patch` and `q4-free-indices-memo.patch`; `git apply --check` passes on that tree (91c20bbf with the four applied, 2026-12-14); the patch holds
measurement scaffolding, the verifier found: the oracle counters `ORACLE_CHECKED` and `ORACLE_SKIPPED`, a
`TATIC_S1_NODIFF` switch in `same_fixpoint` whose block is written twice, the timing and a 4096-cap row in
`k4_budget_series`, a print in `g1_probe`, and the node counters `FV_NODES` and `FI_NODES` of the chain series; runs `2026-12-14-r-s1-caps-*`,
`2026-12-14-r-s1-caps-v-*`). The reading stores each lambda's captures by position (`Positions::caps`, moved out of
the walk's slots at the end), and `gate.rs` (`captures`, `source_fn`, `width_check`) and `jit/compile.rs`
(`Combinators::register`) read the list of their position instead of calling `free_vars`, so the production code has
no call of `free_vars` left and the function is `#[cfg(test)]`, where only the assertion in `Slots::add` calls it (a
production caller is now a compile error: the guard, with no script). All four sites hold the reading's position
when they ask (read from the code; the verifier agreed). Equality of the lists with `free_vars` in content and order
was checked at run time on 50,546 lambda positions of the 1869-row probe (18 skipped, their memo past 2000 nodes, so
those rest on the code only); the line counts of the production change are gate.rs +20/-21, reach.rs +26/-7,
compile.rs +32/-32.
Checks on the spike tree (which has 12 lib tests failing before and after, the same names): lib 373 passed and 12
failed before, 374 and 12 after (the new test); `tatic-wasm` 82 passed; the integration binaries `compile_fuzz` (6
passed, 1 failed) and `golden_wat` (3 and 1) fail the same way in a base build; the census replay (1806 rows) is
byte-identical before and after on both routes (compared as saved files; not rerun by the verifier); the probe has
1869 rows, not the 1870 the report gave: 1848 `Accepted`, 1 `NotCovered` and 20 declined by the reading, and no row
differs in any column (the verifier's `diff` of the two outputs). The verifier's 16 hand terms in two forms (the same
lambda at two counts, gaps, three levels, a `Rec` with captures, nested `Rec`, self as a value, mixed arity, wide
captures, returned closures) gave 85 identical rows from the two builds, none disagreeing.
Trust direction. The reading imports nothing from `gate.rs` or `compile.rs`, and `the_width_check_shares_no_code_with_the_builder`
passes. A builder that lays the captures out in another order than the reading's (a copy of `Positions` with every
list reversed, so callee and caller agree with each other) is `Rejected` at the walk layer, where with the reading's
layout the term is `Accepted` (the new test `a_builder_that_lays_captures_out_in_another_order_than_the_reading_is_rejected`).
The verifier planted two faults of its own: a builder that reverses lists of two or more captures leaves 5 of its
16 terms `Rejected(Walk)` (27 of 85 rows) where all are accepted without it, and a reading that drops the last
capture of a list of two or more makes those terms decline in the builder (it fails closed), never accepted wrong;
under that second fault one row, `rec:k0_base_identity`, printed `panicked`, which does not occur without it and was
not explained or investigated. A fault in the reading's own list that keeps every needed variable is common to
builder and gate and is not seen, as a fault in `free_vars` was before.
Cost. On a chain of nested lambdas the base spike tree walks, in `compile` and in `gate`, `free_vars` with 1,508,510
and 4,531,555 node visits at d = 1000, 9,396,260 and 28,203,805 at 2500, 37,542,510 and 112,657,555 at 5000; the
gate's count is 3.004 times the compile's (6d + 25 more than three times), not exactly 3. After, `free_vars` is 0 in
production by construction and `free_indices` visits 2d + 13 nodes per stage (2013, 5013, 10013). Compile time falls
from 395, 3835 and 33770 ms to 22 to 44, 43 to 53 and 75 to 77 ms (single runs, shared machine, with the test-only
differential of the solver off; with it on, 44, 126 and 370 ms). The gate's gain is not shown end to end: on the chain
the verdict is `NotCovered` at the work budget of 2,097,152 in both builds, so its 2.7 to 5.6 s after the change is
the kernel's cap, and the 4096-cap rows (40 to 87 ms at d = 1000 to 5000) exist for the new build only and may stop
before all three sites run, so they bound nothing. The reading still refuses the capture-every-parameter family from
d = 400, before and after. Not measured by either side: `read_var` and `build_read` (and the reading's `Slots::var`)
look a variable up in the capture list by position, so they are quadratic in a list's length for a lambda that reads
many distinct captures, uncharged in the gate and the compiler. On the landed tree before the memo (read from `git show`, not run) the same four sites and the reading's
`Slots::add` called `free_vars`, five walks; with the memo landed the reading is not one, so a port would take four
walks to none, in a change the report reads as the same size or smaller (inference, not tried; that parked entry was
deleted when the port landed, next paragraph).

Landed as S1 of the grouping plan (2026-12-15). `Positions` carries each position's parameter count (`counts`, still
`peel`'s whole chain) and its captures (`caps`, moved out of the walk's own lists), `shape::peel_at` takes a count, and
the gate's `captures`, `source_fn` and `width_check` and the builder's registry read them by position; `free_vars` is
compiled for tests only, so a production caller no longer builds. Against the baselines taken on the code before it,
with a throwaway probe patch on both sides: the census replay's 1806 rows are byte-identical plain and through the
pipeline and so is every row's module text (runs `2026-12-14-grouping-b0-plain` and `-pipe` against
`2026-12-15-grouping-s1-plain` and `-pipe`), the probe's 1954 rows and 1939 module texts are identical
(`2026-12-15-grouping-b0-probe2`, `2026-12-15-grouping-s1-probe`), `compile_fuzz` prints the same 943 table counts,
and `cargo test -p tatic -p tatic-wasm` passes 483 where it passed 481 (six test binaries; the lib 377 for 375, the two new tests)
(`2026-12-15-grouping-b0-lib`, `2026-12-15-grouping-s1-lib`). The oracle assert of `Slots::add` ran on 175,889 lambda
positions in the plain replay, 31,771 in the pipeline replay and 67,233 in the probe, and was skipped on 9, 9 and 18
(the memo past 2000 nodes; `PARKED.md`, "Capture lists past the oracle's 2000-node limit"). The probe's count differs
from the spike's 50,546 because the trees and the probe's rows differ. No time was measured. The probe compares the
installed fragment with `eval` by strict equality of the two results, and 8 installed rows differ on some sample,
before and after alike; the first differing sample of each is a division failure, a trap in the fragment and a
`DivisionError` in `eval` (a failure reported two ways; a filtered rerun of the probe, not recorded, and the later
samples of each row were not printed).

Landed as S2 of the grouping plan (2026-12-15, commits 4309e432 to b5d06d1d). The reading's scan
(`gate/reach/scan.rs`) gives each lambda occurrence a parameter count from how its values are called, each closure
call has its own form (`Reach::nested`: one argument at a time unless its head's class holds a closure of two or more
parameters), `sites_agree` checks every hop's width and `kinds_agree` the number marks; `Reach::nest`, `nest_calls`
and `widths_agree` are gone. With u1 (25e6bb77) a literal head's count is `shape::classify`'s: both census replays, every
module text and the probe's 1954 rows are the same before and after it (`2026-12-15-grouping-s2-pre-u1-plain2`,
`-pipe2`, `-probe2` against `2026-12-15-grouping-u1-plain`, `-pipe`, `-probe`), and the three-reference differential
with u1's rule in its reference has no mismatch on the corpus, the census and 25,000 random terms
(`2026-12-15-grouping-u1-q3`). Against the baselines taken before S1, with the throwaway probe patch on both sides:

- Census replay through the pipeline: 1805 `Accepted` and 1 `NotCovered` before and after; the 308 rows that were
  uncurried and flat keep their module text byte for byte, and the most tables in one module falls from 28 to 10
  (`2026-12-14-grouping-b0-pipe`, `2026-12-15-grouping-u1-pipe`).
- Plain census replay (no specialiser): 1667 `Accepted`, 135 `NotCovered` and 4 not compiled before; 1662, 135 and 9
  after. The 5 rows `Accepted` before and not compiled now are (`38a5b69564`, `403e1177fc`, `64d42b05ca`, `7cdf2ff5c3`,
  `d481fa1a27`; each has an `if` on a constant condition with a number on one arm and a closure on the other, which
  the marks refuse, and the pipeline installs all five). The 373 rows that were uncurried and flat keep their text; the
  most tables in one module is 98 on both (`2026-12-14-grouping-b0-plain`, `2026-12-15-grouping-u1-plain`).
- Probe (`2026-12-15-grouping-b0-probe2`, `2026-12-15-grouping-s2-probe`): of the baseline's 1954 rows 1914 installed
  and 1924 do now, none stops installing, and the 8 installed rows that differ from `eval` are the same 8 with the same
  counts. Rows that go through the curry fall from 292 to 15. A direct-route row per census term (`try_compile` alone,
  1806 more rows) gives the plain replay's verdicts with 9 declined, and its 8 differing rows are those 8 terms.
- Four hand rows of the direct route that were flat and uncurried have another module text: `h5-pass-through-and-hand-back`
  (two copies) now has a flat and a nested call, `v4-diamond-higher-order` and `v4b-diamond-passes-on` are all nested,
  each with 3 tables for 2. A lambda of two binders handed to a let-bound function is the argument of a head the scan
  does not know, so it reads one parameter, and its call is two dispatches and a heap-allocated partial application
  where it was one dispatch (read from the scan's rules and the text of `v4-diamond-higher-order`, not traced).
  All four are `Accepted`, installed and equal to `eval`. Accepted as an exception by the user (2026-12-15; `PARKED.md`,
  "A lambda handed to a let-bound function reads one parameter").
- The oracle on the census: 1806 terms, 5 declined by the reading, 101,582 runs, 12,678,962 closure calls observed, no
  containment and no width violation (`2026-12-15-grouping-s2-oracle`).
- `compile_fuzz`: 919 compiled terms, at most 10 tables in a module (943 and 28 before), no ill-typed kind installs
  (`2026-12-15-grouping-b0-fuzz`, `2026-12-15-grouping-s2-fuzz`).
- Of 18 planted faults in the scan, the walk, the two checks, the gate's draw order and the width check, 16 failed a
  test; a `Rec` value kept whole where the walk declines it and `sites_agree` answering yes survived, and each now
  fails one test written for it (`2026-12-15-grouping-mutants`; the two checked by planting them again, not
  recorded as runs). With the first of the two planted the per-hop check still refuses every wrong call, so that
  decline costs precision only (an argument from the code).
- Tests: the lib 401, `tatic-wasm` 82, `compile_fuzz` 7, `golden_wat` 4 (`2026-12-15-grouping-s2-lib`, `-fuzz`); the release-only twin of the rejected-trace test, edited at S2, passes in a release build
  (`2026-12-15-grouping-s2-release-twin`).

What changed in behaviour: a mixed-arity term the reading takes compiles as written, each call in its site's form (no
curry; all nested in the tests that pinned the old curry, a flat and a nested call in the `h5` rows); a closure used as
a number is refused by the reading before the type check sees it, where a number called and an over-applied closure
still reach the type check; five goldens that were raw declines are modules; a builder handed a changed count
builds no module at all (12 of 12 positions tried), so no test shows the gate rejecting a forged grouping, and that
rests on the width check's own tests and the planted faults. No time was measured.

The entry gates before S3 (2026-12-15; a throwaway tree, the S2 probe tree with k4's no-`I` switch,
`docs/runs/2026-12-15/patches/grouping-arms.patch`; runs `2026-12-15-grouping-arms-gen`, `-arms-id`, `-arms-expand`).
Two arms, the curry as landed (with the `I`) and its `Rec` expansions alone.

- `BadTrace`. The parked fault is on the landed curry too: a multi-binder `Rec` used as a value whose body is itself
  a multi-binder `Rec` (minimal: `(lam (x) (rec f1 (v2 v3) (rec f4 (v5 v6) 0)))`). Both were expanded; once the `I`
  redexes are contracted the inner expansion's binders join the outer chain, and the outer `Eta` step meets a `Rec` of
  four binders under two ("rec arity differs from the binder count"). Fixed in 4f6e6d7b: a `Rec` that is a `Rec`'s
  body is rebuilt as it is, and the trace's `Eta` steps are those of the rewrite alone (the scan for redexes the base
  holds could add one). The second message of the t3 paragraph, "replay does not end at the claimed term", is k4's
  switch alone: without the `I` it still read an identity applied to a lambda as an inserted redex, so a base holding
  `(let (v REC) v)` had its own redex contracted; the arm here recognises no inserted redex, as S3's code would. With
  the generator of t3 on the curry and the checker directly: 76 of 4000 terms failed in both arms before (and 83 more
  under k4's switch alone), none of 30000 (seeds 11 to 13) in either arm after (counted directly, not recorded). Through the
  pipeline no `builder_bug` in the generated terms of the table below, in either arm (a debug build, where it panics,
  and no `Decline::Bug` row either). The panic under the
  planted capture fault of the s1 paragraph was this second kind (`PARKED.md`, "A panic under a planted capture
  fault", an entry deleted at S3; an inference from its recorded message).
- Census and corpus: nothing lost. The pipeline replay's 1806 rows are identical in both arms (1805 `Accepted`, 1
  `NotCovered`; 1353 specialised, 453 as written). The probe with the `I` equals the S2 probe row for row (so the fix
  moved none); without the `I` it differs in the 15 curried rows alone, each still `Accepted` and equal to `eval` on
  every sample, with one to six fewer positions and less gate work (`rec:value_argument` 99612 to 88460), and
  `rec:k0_and_k1_of_one_rec` now mixes a flat and a nested call (4 tables to 2). Of 5531 wat files 5516 are identical.
- Generated terms, through the pipeline in both arms (the templates' row counted directly, not recorded, its lost
  terms kept in `docs/runs/2026-12-15/arms-templates-lost.tsv`; the other rows are `-arms-gen`):

  | family | terms | compiled with the `I` only | compiled without it only |
  | --- | --- | --- | --- |
  | m1's typed templates | 3312 | 75 | 0 |
  | m1's typed generator, seeds 1 and 2 | 3000 | 6 | 66 |
  | the compile fuzz's generators | 6000 | 0 | 0 |
  | t3's untyped `Rec` generator, seeds 11 and 12 | 12000 | 0 | 281 |

  The 75 lost templates are one kind: a call site reached by a lambda of two binders and by a lambda of one binder
  that returns a lambda (the sites `in-a-loop`, 25, and `loop-carried-swap`, 50); the reading refuses a class of two
  counts, and the `I` curry was its fallback (`PARKED.md`, "What the one-count rule still declines" (the 75 compile since 2026-12-17)). The 6 lost generated terms were not classified (one minimised example per seed is in the
  run's log). The 66 gained hit the table cap with the `I`; of the 281 only the two minimised examples were read, each
  a bare multi-binder `Rec` returned as a value (`(lam (x) (rec f1 (v2 v3) x))`).

The spec's pass condition holds (none lost in corpus and census, the other losses parked); S3 is the user's decision.

Landed as S3 of the grouping plan (2026-12-16, on the user's go). `jit/specialise.rs#expand_recs` replaces the curry:
the one rewrite left is the eta expansion of a bare or under-applied `Rec` of two or more binders, its trace `Eta`
steps alone; the shared identity, `inserted`, `strip`, the `BetaV` half of the trace and the decline of a base holding
an `I (\..)` are deleted, and a lambda chain is not rewritten at all (the reading counts its parameters).

- Against the entry gates' "expansion alone" arm (`2026-12-15-grouping-arms-expand`), on the probe tree with the landed
  `specialise.rs` (run `2026-12-16-grouping-s3-probe2`; that tree's `compile.rs` and `jit.rs` are the arms tree's, so the
  landed renames are covered by the suites alone): the pipeline replay's 1806 rows, the probe's 3760 rows and the
  5531 wat files are identical, so the 15 rows that needed the `I` curry are `Accepted` through the expansion with the
  arm's fewer positions and less gate work, and nothing else moved.
- The oracle's census replay in the same run: 1806 terms, 101582 runs, 0 violations, 0 width violations, 0 mapping or
  result mismatches (the S2 figures).
- The trace fuzz, recorded this time (same run; the t3 generator, 10000 terms at each of seeds 11 to 13): no trace the
  checker rejects. 13557 terms have nothing to expand; of the 16443 expanded and checked, 836 then compile and 15607
  are declined (`Outside`).
- The suites (`2026-12-16-grouping-s3-lib1`): 493 passed, 0 failed. No wat golden moved; `gate_work_census.txt` moved in
  two rows, the two partial applications of a self-recursive combinator, by less work (60137 to 50234 and 63973 to
  53676 in the first count).
- One behaviour the `I` hid: a lambda whose body is a bare `Rec` now takes the expansion's binders into its own chain,
  the entry's included (`\u. R` becomes `\u x1 x2. R x1 x2`), so such an entry compiles at arity 3 (with the `I` its body was a closure; read from the code, not run). The 281
  terms the entry gates counted as gained are likely this (an inference: only their two minimised examples were read,
  both a lambda returning a bare `Rec`); a test pins it
  (`expand_recs_lets_a_lambda_take_the_binders_of_the_rec_it_returns`), and `jit.rs` installs a fragment only for a
  call of its arity.
- What S3 costs is the entry gates' loss, now without a fallback: `PARKED.md`, "What the one-count rule still declines" (the 75 compile since 2026-12-17).

The `Rec` decline, removed (2026-12-16). The walk declined a `Rec` value the scan did not see called with its whole
chain, and `resolve` answered for it; both are deleted. A `Rec` is now read with its whole chain whatever the scan
says, and a call that gives it fewer arguments fails `sites_agree`, the check that already refused every such call
with the decline planted off. Measured on a throwaway tree with the old arm behind a test-only switch
(`docs/runs/2026-12-16/patches/grouping-h2-probe.patch`, on top of the S3 harness), old arm against new on each term:

- The census, through the pipeline (`2026-12-16-grouping-h2-arms2`): the replay's 1806 rows, the probe's 3760 rows
  and the 5531 wat files are identical to S3's (`2026-12-16-grouping-s3-probe2`), and the oracle's line is S3's
  (5 declined by the reading, 0 violations, 0 width violations, 0 mismatches). No census term reaches the deleted arm
  with a different outcome.
- A template family built for the arm, 7 `Rec` values in every context by 7 call forms (1079 terms,
  `2026-12-16-grouping-h2-arms`): 88 move, all from unread to read, all still `Accepted`; 70 of them now compile as
  written where they needed the `Rec` expansion, and 18 are read but still take the expansion. The m1 templates
  (3312): 18 move the same way, 5 to as written. On both families the engine's answer equals `eval`'s on every term,
  moved or not.
- Random terms, outcome only (the engine step is skipped: `eval` has no step budget, and the first run died of a
  stack overflow in its t3 step, exit -1073741571; that the term it died on diverges was read off the term, not
  shown by the log): t3 at seeds 21 to 23, 9000 terms,
  12 move (2 to as written, 8 read and still expanded, 2 read and still `Outside`); the m1 generator at seeds 21 and
  22, 3000 terms, none move. No term goes from read to unread, and none changes verdict.
- The suites with the change (`2026-12-16-grouping-h2-lib2`): 494 passed, 0 failed, no golden moved; one reading test
  changed its claim, a `Rec` handed to an unknown head, which was `None` and is now read with its whole chain.

What is left of the limit: a `Rec` that reaches a call only through an unknown head is still read nested and
declined, as a lambda is (the nest is decided from the walk's joins before the solve). 122 + 88 of the 1079 template
terms stay unread and take the expansion (488 more are unread and `Outside`); that this limit is their cause is an
inference, since the run records outcomes and not reasons.

Splitting a class of two widths, three prototypes (2026-12-16; mode 1 was built the next day, two paragraphs down). The 75 template terms S3 lost
(`PARKED.md`, "What the one-count rule still declines" (the 75 compile since 2026-12-17)) end in `None`, by a reading of the code and of the first term (no run records which step declines), because
the loop parameter's use node says 2 (it is called with two arguments), the lambda of two binders handed to it is
read at 2, and the `if` that hands it a lambda of one binder resolves to 1: one class, two arities, and `sites_agree`
refuses. Three ways to read every member at one parameter, behind a switch on the throwaway tree
(`docs/runs/2026-12-16/patches/grouping-h4-probe.patch`, against a4fa5f18 with the S3 harness applied; it holds the
h2 harness too, and the `Rec` decline is dropped in both arms), switch off against on:

- Mode 1, an atom from a supplier of one width: in the scan, a lambda of one binder or a `Rec` that is passed on to
  a use node tells the node its chain (`flow(n, Count(m))`), so the node's count meets what it is given as well as
  how it is called.
- Mode 2, the same from every supplier, lambdas of two or more binders included.
- Mode 3, a second reading: when the reading is `None`, read once more with every lambda value at one parameter
  (what the `I` curry did, as a reading and with no rewrite).

| | mode 1 | mode 2 | mode 3 |
|---|---|---|---|
| the 75 lost terms: `Accepted`, installed, equal to `eval` | 75 | 75 | 75 |
| of them read as written (27 compile as written, 21 rewritten) | 48 | 48 | 48 |
| of them unread as written, `Accepted` through the `Rec` expansion, which now reads | 27 | 27 | 27 |
| m1 templates (3312) that move, the 75 among them | 146 | 146 | 233 |
| of them, as written before and rewritten after | 24 | 24 | 24 |
| of them, unread before and read after, rewritten both times | 47 | 47 | 134 |
| h2 templates (1079) that move, all `Outside` to rewritten `Accepted` | 4 | 4 | 4 |
| census replay (1806 rows) | same | same | same |
| probe rows (3760) that differ from S3's | 0 | 3 | 0 |
| oracle on the census | S3's line | S3's line | S3's line |

(`2026-12-16-grouping-h4-proto2` for the templates, `2026-12-16-grouping-h4-census` for the census; `-h4-proto` is a
failed build of the harness. No template term is bad in any mode: no violation, mismatch, rejection, wrong answer or
panic; the probe's 16 rows with a wrong engine answer are S3's own 16, unchanged.) What the table says:

- All three recover every lost term through the pipeline, but only 48 by reading the term as written: the other 27
  stay unread as written in every mode and are `Accepted` because their `Rec` expansion, declined before, now reads.
  So the account above does not cover those 27 as written (why they stay unread is in the next paragraph: 15 hold a
  `Rec` called short of its chain, 12 a `Rec` value in a class with a lambda read at one parameter).
- Mode 2 costs what the survey said it would: the read of part of a chain. Three hand rows of the probe
  (`i2-h3-arity-conflict`, `i3-h3-arity-conflict`, `k4-a4-call-over-by-2`) go from one grouped call to all calls
  nested, still `Accepted`, with more gate work (181205 to 191598 and 77275 to 99526 in the first count). Mode 1 keeps them.
- Mode 3 is not free of movement, though it only acts where the first reading is `None`: 24 templates that compiled
  as written now compile rewritten, in every mode (likely because the pipeline tries the specialised term first and
  that term, unread before, now reads: an inference, the run records outcomes). The rewritten module is the cheaper
  one to gate and the smaller, with no sign of running slower (next paragraph, its bullet on run time). Mode 3 also reads 87 more of the already
  rewritten templates than mode 1.
- The wat files: the probe's 3725 are byte-identical to S3's in modes 1 and 3 (3 differ in mode 2, the three rows
  above). The replay's 1806 census modules went to one folder that each mode overwrote, so only mode 3's survive,
  identical to S3's; for modes 1 and 2 the census check is the replay table and the probe rows.

The 27 and the 24, looked at (2026-12-16; of this the `Rec` leaf's count is built, and mode 1 the next day, below). A marker on the throwaway tree
(`docs/runs/2026-12-16/patches/grouping-j-probe.patch`, against the h4 tree) records the stage at which the reading
of a term as written stops, with mode 1 off and on (`2026-12-16-grouping-j-probe`: the 75 lost terms and the 3312 m1
templates; `-j-probe2`: the 75 again with the walk's stop named, and six minimal terms; the six and the 75 are the 81 lines of
`docs/runs/2026-12-16/j-min-terms.tsv`, which the run rows call `j_min_probe.tsv`).

- The 27 stop at the same stage with the switch off as with it on, for two causes, and in neither is the second
  width a lambda's, so no reading of the lambdas removes it. 15 stop in the walk at a call that `jit/shape.rs#classify` gives no shape (`Shape::OtherCall`): each holds
  the variant `rec-then-pap`, `(lam (a) ((rec r (i b) ..) 2))`, a literal `Rec` head given fewer arguments than its
  chain, and the minimal term `min/rec-pap-head` stops the same way. Of the 529 m1 templates that hold the variant,
  499 stop in the walk as written in both arms (that run does not name the walk's stop, so `OtherCall` for them is
  read from the 15). The other 12 stop at `sites_agree`: each holds `rec-flat`, a `Rec` of two binders as a value,
  in one class with a lambda read at one parameter. A `Rec` value always takes its whole chain, so no reading of
  the lambdas gives the class one count while a lambda in it is read at one; the expansion wraps the `Rec` in a
  lambda of two binders, which can be. (A print of the failing hop's members showed a `Rec` at 2 beside lambdas at 1
  in the terms looked at; that quick run has no row and its output was not kept.)
- A gap beside the 12: `gate/reach/scan.rs#leaf_chain` has no count for an `if` with a `Rec` leaf, so in
  `(if c (rec r (a b) ..) (lam (a b) ..))` the lambda is read at one parameter and the class stops at `sites_agree`
  though both arms take two (`min/if-rec-and-flat`; with two lambdas, `min/if-flat-and-flat`, it reads). A fourth
  switch, one row in `leaf_chain` (a `Rec` leaf counts its chain), off against on: the minimal term goes from
  unread to read and compiles as written; 39 of the 3312 m1 templates move from unread to read (30 then compile as
  written, 9 stay rewritten) and 8 of the 1079 h2 templates (all to as written); none of 3000 + 3000 generated terms
  moves (t3 and m1gen, seed 21, without the engine); no term is bad in any family
  (`2026-12-16-grouping-j-leaf`, whose t3 family overflowed the stack for want of `TATIC_H2_NOENGINE`, a limit of
  the harness, after the three template families had finished; `-j-leaf-t3` reran t3 and m1gen with it). Built the same
  day (k1): `leaf_chain` counts a `Rec` leaf with its chain, pinned by
  `gate/reach/tests.rs#an_if_with_a_rec_leaf_takes_the_chain_its_leaves_share`; the suite passes with no other test
  changed (`2026-12-16-grouping-k1-suite`, 426 tests). Three more minimal terms hand the closures to a let-bound
  function, which the scan does not follow (`PARKED.md`, "A lambda handed to a let-bound function reads one parameter"), so they say nothing here.
- The 24 templates that go from as written to rewritten under mode 1 gain on every static measure: the rewritten
  module takes less gate work in all 24 (new over old 0.62 to 0.86, median 0.76; 3,467,931 to 2,620,878 in all) and
  has fewer instructions in all 24 (0.58 to 0.82; 3570 to 2542), fewer functions (266 to 196) and fewer
  `call_indirect`s and tables (86 to 48 each). The module of the term as written is the same with the switch off
  and on (24 of 24 rows equal), so mode 1 changes which term is installed, not how the written one compiles. Six
  more templates stay rewritten and get a cheaper module (173,691 less work in all).
- Run time of the 24 (k2, 2026-12-17; `docs/runs/2026-12-16/patches/grouping-k-probe.patch`, the names in
  `docs/runs/2026-12-16/k-moved-templates.tsv`): per term one engine installs it with the switch off and one with
  it on, and each is called through `JitEngine::apply` on four inputs. Counted in retired instructions
  (`2026-12-17-grouping-k2-icount2`, `docs/runs/2026-12-16/scripts/k2_icount.ps1`: each arm with and without
  50,000 calls on each input, 3 runs each, medians; the rows name next-f's commit, the exe is the probe tree's):
  the test process without calls (the templates built, the 24 parsed, installed and checked against `eval`) takes
  9.50 G with the switch off and 7.76 G with it on (0.82), and the 4.8 M calls add 15.71 G against 15.17 G (0.966: about 3270 against 3160
  instructions a call, the engine's own call path included in both). The counts without calls repeat to 0.2% but
  for a first run 1.6% and 3% high, so the ratio is good to about 0.02 (`2026-12-16-grouping-k2-icount`, with a
  tenth of the calls, could not tell the arms apart). Timed (`2026-12-17-grouping-k2-time2`: rounds of 20,000
  calls on each input, off then on in every round, the least of 21 kept, no lease, total load 36%; the leased run
  `2026-12-16-grouping-k2-time` was refused for a busy machine): on over off is 0.974 summed over the 24 (median
  0.98, 0.88 to 1.09, 18 faster and 6 slower) at about 600 ns a call. The six that stay
  rewritten read 1.03 summed (3 faster and 3 slower), as far from 1 the other way. So the rewritten module does
  slightly less work a call, by the count, and the timing shows no sign of it being slower and cannot size a gain.
- Mode 1's moves of the installed form over the 3312, counted: 24 as written to rewritten, 27 declined to as
  written, 48 declined to rewritten (the 75), 1 declined in both (`eta-expanded-param/rec-flat/rec-flat`), 388 as
  written and 2824 rewritten in both (47 of those go from unread to read).

The one-count rule, built (m1, 2026-12-17; decision i1). Mode 1's lambda half is now a rule of the scan
(`gate/reach/scan.rs#scan`): a lambda of one binder (a `Rec` of one binder too since q1, below), which can be read at one parameter only, says one to the node
it is handed to, so the other values the node holds are read at one too. A lambda of more binders says nothing,
since it can be read at fewer (mode 2's cost above). Mode 1's other half, a `Rec` saying its chain, is cut: with
it off, the 75, the 3312 m1 and the 1079 h2 templates fall in the same categories and the probe's 122 hand,
corpus and shape modules are byte-identical (`2026-12-17-grouping-m1-norec`, a mode 6), and no test could pin it
(mode 6, by its results, kept a `Rec` of one binder, which the built rule did not until q1: the paragraph on the built rule on the corpora, below).
The rule has a cost through the shared use nodes: one head lambda written twice is one node, so a lambda of one
binder handed to one occurrence ungroups the call of the other (`PARKED.md`, "Use nodes keyed by the lambda's hash"; no census
row shows it; counted over the corpora below). It is pinned by
`gate/reach/tests.rs#a_lambda_of_one_binder_handed_to_a_node_lowers_it_to_one` and
`#a_lambda_of_one_binder_lowers_an_equal_heads_other_occurrence`, and the suite passes with no other test changed
(`2026-12-17-grouping-m1-suite2`). Mode 1 and the `Rec` leaf's count were run together on the throwaway tree, off
against on (a mode 5 that is modes 1 and 4, and the mode 6 above, `matches!` edits to the j tree, not saved as a
patch; `2026-12-17-grouping-m1-both`, `-m1-census`; the built rule itself ran in the suite only, until the p runs below):

- All 75 lost terms are `Accepted`, installed and equal to `eval` (27 as written, 48 rewritten; 48 are read as
  written, the other 27 through their expansion).
- 185 of the 3312 m1 templates move, each category the sum of mode 1's (146) and mode 4's (39) alone, so no overlap
  shows: 24 from as written to
  rewritten, the 75, and 86 from unread to read (30 then compile as written, 56 stay rewritten). One stays
  declined (`eta-expanded-param/rec-flat/rec-flat`).
- 12 of the 1079 h2 templates move (4 from `Outside` to rewritten, 8 from rewritten to as written), and none of
  3000 generated terms (t3, seed 21, without the engine). No term is bad in any family.
- The census: the pipeline replay's 1806 rows are byte-identical to mode 1's (which were S3's), the probe's 3725
  wat files are byte-identical to mode 1's, and containment has 0 violations over 1806 terms.

A `Rec` called short of its chain keeps no shape, by decision (l1, 2026-12-17; `PARKED.md`, "A literal `Rec` called short of its chain has no shape"). What is still declined:
`PARKED.md`, "What the one-count rule still declines".

The built rule on the corpora (p, 2026-12-17). The harness was ported once to the tree as built (8cb38a73;
`docs/runs/2026-12-17/patches/grouping-p-probe.patch`, both arms the built tree), so the numbers above no longer rest
on the throwaway switch alone:

- Same as mode 5 (`2026-12-17-grouping-p2-built`): the 75 (27 as written, 48 rewritten, all `Accepted`, installed and
  equal to `eval`), the 3312 m1 templates and the 3000 generated terms fall in the same categories; the 30 names of
  `docs/runs/2026-12-16/k-moved-templates.tsv` install rewritten; the census replay's 1806 rows and the probe's 3725
  wat files are byte-identical to mode 5's, and containment has 0 violations. No term is bad.
- Not the same: 4 of the 1079 h2 templates that modes 5 and 6 compiled (rewritten, installed) are declined `Outside`
  as built (488 declined against 484). The rule as first built said one for a lambda only; the prototype's lambda half said it
  for a `Rec` of one binder too (an inference from the results below: the mode edits were not saved). The three of
  the 4 the prototype printed hand a `Rec` of one binder to a
  parameter that also holds a `Rec` of three. So the sentence above that the `Rec` half is cut without a category
  moving is true of mode 6, which kept the one-binder `Rec`, and not of the built rule. With the built rule widened
  to a `Rec` of one binder (an environment switch on the ported tree, `2026-12-17-grouping-p2-rec1`), the 4 compile
  again and nothing else moves: the 75, the m1 templates and the generated terms keep their categories, the census
  replay and the 3725 wat files are byte-identical to the built tree's, and containment has 0 violations. Built since (q1,
  2026-12-17): the rule drops its lambda-only test, so a lambda or a `Rec` of one binder says one
  (`gate/reach/tests.rs#a_rec_of_one_binder_handed_to_a_node_lowers_it_to_one`,
  `jit/compile/tests.rs#a_loop_parameter_holding_recs_of_one_and_three_binders_compiles_expanded`, one of the 4; suite
  `2026-12-17-grouping-q1-suite`). The built rule on the corpora (s2, `2026-12-17-grouping-s2-built2`, the harness on the built
  tree, `docs/runs/2026-12-17/patches/grouping-s-probe.patch`) is the switch's, by category of every corpus and row for row in the census: the 75, the 6, the 1079 h2
  and 3312 m1 templates and 3000 generated terms keep their categories, the census replay and the 3725 wat files are
  byte-identical, and containment has 0 violations.
- The 6 generated terms S3 lost were recovered by rerunning the arms tree with each lost term printed
  (`2026-12-17-grouping-p4-six2`; `docs/runs/2026-12-17/p4-six-terms.tsv`; the first try, `-p4-six`, ran no test: the
  saved arms patch left out the two `mod` lines of `gate/tests.rs`, added to it since; the print is
  `docs/runs/2026-12-17/patches/grouping-arms-six.patch`). All 6 are still declined `Outside` as built
  (`2026-12-17-grouping-p3-occ`) and with the widened rule (`-p2-rec1`). As written each stops in the walk at a call
  `classify` gives no shape (`-p3-occ`; each holds a `Rec` of two or more binders, and a `Rec` called short of its
  chain is the likely call, not shown); its expansion,
  of the source and of the specialised base alike (`docs/runs/2026-12-17/p4-six-expansions.tsv`), stops at the
  per-hop check (`2026-12-17-grouping-p4-expanded`).
- The one declined template, `eta-expanded-param/rec-flat/rec-flat`, hands one `Rec` to a parameter twice, once bare
  and once inside its own eta wrapper. Expanding the bare one gives the wrapper the base already holds, and
  `expand_recs` refuses a base that holds an expansion's redex. With both bare, or the second `Rec` differing in one
  literal, the expansion compiles (`jit/compile/tests.rs#a_rec_handed_bare_beside_its_own_eta_wrapper_is_declined`).
  Left declined by decision (o1, 2026-12-17).
- How often the shared use nodes cost a count (`2026-12-17-grouping-p3-occ`). The ported scan can key its nodes by
  occurrence instead of by hash; the probe solves both and counts the terms where some argument or body a node
  stands for would be read at another count (`scan.rs#resolve` of the two values). It finds the pinned hand term (a scratch run, not recorded).
  None of the 1803 census terms it scans (of 1806) has one, and none of the 1079 h2 templates; 20 of the 3312 m1
  templates do (12 of the site `known-head-over-and-pap-same-text` and 7 of `known-head-pap-and-value`, both written
  to put one head at two occurrences, and 1 of `eta-expanded-param`; all 20 install
  rewritten), 2 of the 2141 generated terms it scans (of 3000), and all 6 of the lost generated terms, in their
  source's expansion too (`docs/runs/2026-12-17/p3-wider.tsv`; the expansions in `2026-12-17-grouping-p4-expanded`). A wider count is not a gained call: the walk still
  reads by hash.
- Occurrence keys do not get the 6 read (r1, `2026-12-17-grouping-r1-tagged2`, the ported tree with the widened
  rule as a switch). Instead of a walk that follows occurrences, each lambda occurrence of a term is made textually
  unique by a tag that keeps its value (`docs/runs/2026-12-17/scripts/tag_occurrences.py`), and the probe above then
  finds no lambda at two occurrences in any tagged term, so the hash-keyed reading of the tagged term is its
  occurrence-keyed reading. Only the reading's stage is compared: the tagged terms do not compile (the builder
  declines a tag form; not looked at). The 75 tagged stop in the reading where the 75 untagged do, term by term (48
  read, 12 at the hop check, 15 at a call without a shape), so the tag adds no refusal of its own. The 6 tagged stop
  where the 6 untagged do, by every route the pipeline has: as written at a call without a shape, and both
  expansions of each at the per-hop check (`docs/runs/2026-12-17/p4-six-expansions-tagged.tsv`, 18 rows). What this
  shows is for the tagged terms, which differ from the originals by the tags alone. A first tag form
  (`2026-12-17-grouping-r1-tagged`) wrapped a body without a number in a dead `let`, whose head lambda holds no tag,
  so sharing survived it in 5 of 12 expansions; that run's tagged terms did compile, and the pinned hand term's
  nested call became a mix of nested and grouped under it.
- Why the 6 stop at the per-hop check (s3; the check printing the hop and its class, same patch, run
  `2026-12-17-grouping-s3-off`). In 5 of them a hop of one argument meets a class with closures counted at their
  whole chain: every member in `m1gen-1-374` (5 binders), `m1gen-1-943` (3) and `m1gen-2-274` (2), and two members
  of two binders beside members counted at one in `m1gen-2-208` and `m1gen-2-411`. Nothing told the scan those are
  read one argument at a time. The scan said
  nothing (until t1, below) about the result of a known lambda called with fewer arguments than its chain
  (`gate/reach/scan.rs#scan_args`, the `Less` arm). With that result said to be used in an unknown way, which counts it at one parameter (a switch,
  `TATIC_S_LESS`, in the same patch), both expansions of those 5 are read, and through the pipeline 2 of the 5
  (`m1gen-2-274`, `m1gen-2-411`) are `Accepted` and installed; 3 are read and `NotCovered`, two of them
  (`m1gen-1-374`, `m1gen-2-208`) at the work cap and `m1gen-1-943` before any work: its module's calls form a
  cycle, which the gate does not cover (`gate.rs`, the verdict's text, printed in `2026-12-17-grouping-t1-built`).
  The sixth, `m1gen-2-86`, is another case and stays declined: a hop of two arguments meets a class of one closure
  counted at one and two counted at two. Nothing else moves under the switch (`2026-12-17-grouping-s3-less` against
  `-s2-built2`): the 75, the h2 and m1 templates and the 3000 generated terms keep their categories, the census
  replay and the wat files are byte-identical, containment has 0 violations. Built since (t1, 2026-12-17): a call short of the head's chain says one to the
  head's result (`gate/reach/tests.rs#a_known_lambda_called_short_of_its_chain_says_one_to_its_result`, a term
  reduced from `m1gen-2-274`;
  `jit/compile/tests.rs#a_generated_term_calling_a_known_lambda_short_of_its_chain_compiles_expanded`; suite
  `2026-12-17-grouping-t1-suite`), and the built tree's corpora are the switch's (`2026-12-17-grouping-t1-built`
  against `-s3-less`: same categories, replay and wat files byte-identical, containment 0 violations).
- Why `m1gen-2-86` stays declined (u3; reduced with a throwaway greedy reducer,
  `docs/runs/2026-12-17/patches/grouping-u-probe.patch`). A lambda of one binder says one only to the node it is
  handed to. Here it is handed to a parameter that is then passed on as a loop's parameter, which also gets a
  lambda of two binders and is called with two arguments: the loop's parameter hears nothing of the one, so the
  lambda of two keeps its chain and the hop of two meets both. Handed to the loop directly the same pair is read;
  through one more parameter it is not (two hand terms in the same patch, run in a scratch build, not recorded).
  The nodes' dependencies run from a use back to what is passed to it; the one would have to travel the other way,
  along the pass-on (that explains the hand term only: the next bullet). Not built (`PARKED.md`, "What the one-count rule still declines").
- Three ways to get `m1gen-2-86` read, as prototypes (v2, 2026-12-18; `docs/runs/2026-12-18/patches/grouping-v-probe.patch`,
  arms behind `TATIC_V_ARM`, run from a throwaway tree with the patch, by the scripts in `docs/runs/2026-12-18/scripts/`;
  none built). (1) Unify: a pass-on makes the two nodes equal (each depends on the other).
  (2) Forward: only a node that holds a closure passes its count on to the nodes it is passed on to. Both read the
  hand term of u3 and two more (a lambda of two binders lowered by another use and then passed on; a lambda of one
  binder through an identity; `2026-12-18-grouping-v2-hand`), and neither reads `m1gen-2-86` itself, in any form: the
  pass-on u3 names is not all that stops the real term (`2026-12-18-grouping-v2-screen`; what else stops it under the unify arm:
  the x2 bullet below; the forward arm shows the same class, the y2 bullet). Neither reads a closure the scan never sees as one of one parameter, such as what
  is left of a known lambda called short of its chain and handed on (hand term `partial-app-supply`, same run).
  (3) Retry from the per-hop check: when a hop's class disagrees with its argument count, the use nodes the class's
  closures were read under are lowered to one and the term is read again, until the check holds or nothing new can be
  lowered. It reads those hand terms and `m1gen-2-86`'s rewritten form and both its expansions (the term as written
  is still declined, as the other five are), which the gate then leaves `NotCovered` over the work budget of 2^21
  (not installed). With the retry the one-binder rule and the short-call rule can be switched off (arm 4): the
  three tests written for those two rules pass without them (`2026-12-18-grouping-v2-hand`), and two of the
  reading's tests change, both for the better:
  `a_call_that_meets_two_widths_through_an_unknown_head_is_refused_by_the_hop_check` is now read (with the rules
  on too), and `a_lambda_of_one_binder_lowers_an_equal_heads_other_occurrence` keeps the one grouped lambda the
  one-binder rule lowers (rules off only). What the retry does not read: a class with a `Rec` of two binders or
  more beside a closure of another count (a `Rec` is never lowered), and, since nodes are keyed by the lambda's
  hash, a head written twice where lowering for one occurrence puts a lambda at one beside such a `Rec` at the
  other (hand term `shared-head-rec`, read by no arm, the built tree included). On the corpora (`2026-12-18-grouping-v2-arm3` with the two rules, `-arm4` without, against
  `2026-12-17-grouping-t1-built`) the two arms agree with each other row for row in the categories, and against
  the built tree two things move: `m1gen-2-86` from declined to `NotCovered`, and 87 of the 3312 m1 templates from
  `unread | rewritten Accepted | installed` to `read ok | rewritten Accepted | installed` (the reading now takes
  the term as written; the verdict still comes from the rewritten form). The 75, the h2 templates and the 3000 generated terms keep their categories, 0 bad in every
  family, the census replay and the 3725 wat files are byte-identical. Every reading that retried and then agreed
  did so after one retry (a reading that retried and still failed is not logged here; the y3 bullet below): 288 such readings in the whole
  sweep with the two rules on, 2380 with them off (readings, not terms: a term is read in several forms), the
  most steps of one 4328 and 10010 of the 2^18 the reading may take (the sum over its passes). The retry's cost on
  terms it does not get read: the y3 bullet below. So on these corpora the retry installs no term the built tree
  does not.
- What stops `m1gen-2-86` under the unify arm (x2, 2026-12-18; `docs/runs/2026-12-18/patches/grouping-x-probe.patch`,
  run `2026-12-18-grouping-x2-unify-trace`): in both expansions the failing hop of two arguments meets a class of
  three, two lambdas of two binders read under a use node that says two, and one lambda of one binder read under
  no node at all. A closure value has a node only as an argument of a known head or of a self call, or as the
  result of a known head's body where that is not a lambda's own lambda body (each also through `If` arms; the
  patch's key tracking); this one is born elsewhere (the y2 bullet below), so its count is one from
  birth. An inference from that, not a measurement: no flow between nodes, in either direction, can tell the
  class; only something that sees the class, as the per-hop check does, can.
- The retry with no scan (x3, 2026-12-18; arm 5 of the same patch, run `2026-12-18-grouping-x3-arm5`; not built): every
  closure starts at its whole chain, and a failing class's nodes are lowered to the hop's argument count, then to
  one if they fail again. Its categories on every corpus are the retry's with the two rules off (`-v2-arm4`), row
  for row (the j rows' work differs for one direct form, `m1gen-2-411-src`: 1876872 against 1917703); the census
  replay is byte-identical and containment has 0 violations; 1 of the 3725 files of `watp/` differs (the g1
  template `k4-a4-call-over-by-2`, still `Accepted`, its gate work 99526 against 77275 and its row's `nest=m`
  now `nest=n`: read from the row, a call it grouped is now nested; the wat was not inspected). The cost is in rereads: 7796 readings retried and then agreed (6272 once, 1468 twice, 56 three
  times) against 2380 with the scan, and 3624 retried and still failed (3366 once, 254 twice, 4 three times; 1260
  more failed with nothing to lower; the arms with the scan: the y3 bullet below); the most steps of any 6863 of
  2^18. Two of the reading's tests change beyond the retry's two: one more grouped lambda kept
  (`a_lambda_used_as_a_value_has_its_parameters_read_as_one`), and one partial grouping lost
  (`an_over_applied_heads_result_takes_the_arguments_left_over`, its second term: two lambdas of three binders
  that the scan reads at two are read at one); recorded in run `2026-12-18-grouping-a3-reading-tests`
  (`docs/runs/2026-12-18/scripts/a_tests.sh`: the 26 `gate::reach` tests pass under the base arm, the retry fails
  the hop-check test, the retry with the rules off that and the one-binder test, and this arm those two and these
  two; the probe tree's own `zz_reduce`, which asserts the base arm's failure, fails under all three). So the scan is not needed for any
  verdict on these corpora; what it buys is fewer rereads and the groupings of part of a chain.
- Where that lambda is born (y2, 2026-12-18; `docs/runs/2026-12-18/patches/grouping-y-probe.patch`, run
  `2026-12-18-grouping-y2-born`): it is the argument left over at the entry body's call, a `let` (a known head of
  one parameter) called with its value and one more argument. The walk reads a leftover argument as the argument of a call through
  the head's result, under no node. Its chain is one, so it can never take two: for the class to agree the
  two lambdas of two binders have to be lowered (as the retry of v2 does), and those are the arms of an `if` in argument 1 of a self call, four
  functions below the entry. A scan rule would have to carry "meets a closure of chain one" from the leftover
  argument to that self call's parameter node, through the head's result and whatever the body does with it,
  which is the flow the walk's classes compute (an inference; no such rule was tried). The base and forward arms
  show the same class and the same births as unify, in both expansions.
- What the retry costs on readings it does not rescue (y3, 2026-12-18; runs `2026-12-18-grouping-y3-arm3` and
  `2026-12-18-grouping-y3-arm4`, the v2 sweeps again with the failed retries logged): with the two rules on, 3504
  readings retried once and still failed and 1380 failed with nothing to lower; with the rules off 3528 and 1356;
  with no scan 3624 (above) and 1260. No reading with the scan retried more than once, agreed or failed; the most
  steps of a failed one 496 (326 with no scan). So a failed reading pays at most one reread with the scan (3504 and 3528 rereads a sweep) and up to three
  without (3886 rereads), and the saving of the scan and its two rules is mostly on readings that end agreed (288,
  2380 and 9376 rereads). Categories, the
  census replay and all 3725 files of `watp/` are as in the v2 sweeps. As shares (a2, 2026-12-18; runs
  `2026-12-18-grouping-a2-arm3`, `-a2-arm4` and `-a2-arm5`, the sweeps again with every reading logged,
  `docs/runs/2026-12-18/patches/grouping-a-probe.patch`): a sweep makes 98719 readings in each arm; 20255 (20.5%)
  end with no hop-check verdict, 78464 end at the check, and 4884 (4.9% of all) end failed in every arm. Split
  and matched by entry hash (b2, b3, 2026-12-18; runs `2026-12-18-grouping-b2-arm3`, `-b2-arm4` and `-b2-arm5`,
  `docs/runs/2026-12-18/patches/grouping-b-probe.patch`): all 20255 decline on the first try, none on a reread
  and none in the fixpoint; with the scan 6330 decline in the scan, 5605 at a call of a shape the walk does not
  read (`Shape::OtherCall`) and 8320 elsewhere in the walk, and with no scan the scan's 6330 decline in the walk
  instead (2916 of them at such a call and
  3414 elsewhere, making 8521 and 11734). The declined, failed
  and read readings are the same entries, with the same repeats, in all three arms: 6703 distinct terms
  declined, 811 failed, and none of the 811 is read by any arm.
  By the first point that declines (c2, c3, c4, 2026-12-19; runs `2026-12-19-grouping-c2-arm3` and `-c2-arm5`,
  `docs/runs/2026-12-18/patches/grouping-c-probe.patch`, which labels 24 decline points; counts, replay and
  `watp/` as in the b2 sweeps): no reading declines on a step budget, and six causes cover all 20255 (every one carries a label). With the
  scan: the walk's 8320 (3007 terms) are all a recursive function's own name read through `var` (as a bare
  value, as the head of a self call with fewer or more arguments than parameters, or captured by an inner lambda; the three not
  split); the 5605 unread calls are headed by a `Rec` given fewer arguments than its chain (4554, 1016 terms),
  an `If` (448, 199), a literal (428, 177) or a prim (175, 31), none by a variable, a lambda or a `Rec` with
  enough arguments; and the scan's 6330 (2273 terms) all meet a `Rec` with no lambda directly under it, which `peel`
  does not take. With no scan those 2273 terms stop at a call headed by such a `Rec` (2188 readings, 766
  terms), at such a `Rec` as a value or as the entry itself (1670, 583; the two not told apart), at the own-name read (1744, 669), or at an unread call
  headed by an under-applied `Rec` (488, 160), a literal (120, 52), a prim (82, 31) or an `If` (38, 12); every
  other term gets the label it has with the scan. So for 1349 of the scan's 2273 terms (3858 readings) the
  `Rec` with no lambda directly under it is also the walk's first obstacle, and for the other 924 (2472) the walk meets one of
  the other five first. The labels say where a reading first stops, not that it would be read past that point.
  What the declined terms end as (e1, e2, 2026-12-19; run `2026-12-19-grouping-e1-arm3b`, the scan's arm again under
  `docs/runs/2026-12-19/patches/grouping-e-probe.patch`, which logs each pipeline call, its compile attempts and the
  gate's verdict; tables by `docs/runs/2026-12-19/scripts/e_tab.py`; readings, declines and failures as in c2; the
  run before it, `-e1-arm3`, typed every term at its own parameter count, which is not the engine's check for a
  compiled term): the
  sweep makes 29616 pipeline calls (`compile_specialised_why`) on 8277 distinct terms. A compiled term counts as well
  typed by the engine's own check (`well_typed` of the term as written at the fragment's arity), a declined one by
  `well_typed` at its own parameter count; a term has one outcome, its calls agreeing but for 164 terms that the
  harness gates in some calls and not in others, counted as gated. 5075 of the terms are well
  typed and `Accepted` (1087 as written, 3298
  specialised, 690 through the `Rec` expansion); 2603 are ill typed and declined, and 257 more are declined and typed
  only at a higher count than their own (their result is a function); 310 are ill typed and `Accepted`
  (the engine checks the type before it instantiates or gates, so it installs none of them); 19 are well typed and declined, and 13 well typed
  and `NotCovered` (10 over the budget, 3 on a cycle). The 6703 declined entries of c2 are every term the reading
  was given, specialised and expanded forms among them; 2909 of them are a pipeline call's own term. By the first
  cause of that term's own reading, as terms, well typed, and well typed and `Accepted`: a nested `Rec`'s own
  name 988, 13, 6; the entry's own name (labelled apart here: 972 of the 8320 readings, 316 entries) 155, 7, 6; a
  `Rec` with no lambda directly under it 820, 0, 0; an under-applied `Rec` head 702, 426, 421 (205 through the
  expansion of the specialised term, 160 through the expansion of the term as written, 56 specialised alone); an
  `If` head 195, 192, 192; a literal head 38, 0, 0; a prim head 11, 0, 0. The terms whose own reading fails the hop
  check: 732, 351, 350. So 14 well-typed terms whose own reading declines or fails are not `Accepted`: four of
  `docs/runs/2026-12-17/p4-six-terms.tsv` that compile through their expansion and are `NotCovered` (three over
  the budget, one on a cycle), one m1 template that fails the hop check, and nine terms of the untyped fuzz family t3
  (seven at a nested own name, one at the entry's own name, one at an under-applied `Rec` whose expansion then stops
  at an own name). Of the 257 declined terms typed only at a higher count, 144 have an own reading that declines or fails (91 fail
  the hop check, 45 stop at an under-applied `Rec` head, 7 at a nested own name, 1 at the entry's) and the own
  reading of the other 113 passes the hop check. All 2691 nested own-name entries and all 2273 entries with a `Rec` that has no lambda under it
  come from the family t3; no entry of the census, the templates or m1 declines for either cause.
  The own name read as the function's closure (e2, the same run: on a nested own-name decline the probe reads the
  term once more with the own name seeded as a closure value of its own position, a reading only, nothing compiled):
  of the 2691 entries 1440 then fail the hop check, 921 put a closure and a number in one class, 249 stop at an
  unread call (136 an under-applied `Rec`, 98 a literal, 12 a prim, 3 an `If`), 77 are read with no cycle among
  the reading's call edges and 4 with one (the probe's own test over the calls the reading records, self calls left
  out, standing in for the gate's `call_cycle`, which runs on the compiled records). So the hop check and the kind check stop them, not a cycle. Of the 77, five
  are a pipeline call's well-typed term and three of those are `Accepted` rewritten already: the own name as a value
  (`PARKED.md`, "A `rec`'s self binder as a value") could add at most two terms of the 8277, both fuzz terms, and
  neither was compiled or gated that way.
  Under such a `Rec` with no lambda (the 2273 entries): a variable 981, a literal 488, an application 442, another `Rec` 155,
  a prim 120, an `If` 87; 742 name themselves and 3 are the entry itself. It is a `rec` with an empty
  parameter list whose body is not a lambda, which the grammar takes and `well_typed` refuses wherever it types it
  (it does not type the arm a closed condition leaves out). None of the 820 is well typed, so none can be installed whatever
  the reading does with it (16 are `Accepted` rewritten, 14 specialised and 2 through the expansion as well, and ill typed).
  The under-applied `Rec` head is read through the checked expansion as designed (`PARKED.md`, "A literal `Rec`
  called short of its chain has no shape"): the reading thrown away before an expansion that compiles is one per
  call, 1796 of the sweep's 98719 readings (966 calls on the specialised term, 830 on the term as written).
  Expanding before the reading was surveyed and not built (e4, 2026-12-19, read from the code, nothing run):
  expanding every term first would install some terms expanded that compile as written today (`expand_recs` also
  expands a `Rec` of two or more binders used as a value, which the reading takes whole), and expanding first only
  where a walk finds an under-applied `Rec` head installs the same terms as today at the price of a second walk
  that repeats `classify`'s rule, to save those 1796 readings, each of which stops early.
  The same on a typed draw (f2, f3, 2026-12-19; run `2026-12-19-grouping-g1-typed`, probe
  `docs/runs/2026-12-19/patches/grouping-g-probe.patch`, tables by `docs/runs/2026-12-19/scripts/g_tab.py`, then
  `e_tab.py` on the log it filters): family t3 drawn until 20000 terms are well typed at some parameter count up to 6
  took 120351 draws, so five draws in six are ill typed, and gave 10318 distinct terms. 6100 are well typed and
  `Accepted` (2301 as written, 2582 specialised, 658 through the expansion of the term as written, 559 through the
  expansion of the specialised term). 461 are well typed at their own parameter count and declined: 141 at a nested
  own name, 57 at the entry's own name, 6 at an under-applied `Rec` head (by the decline of the term's own reading;
  3 of the 6 also meet a nested own name in a later form), and 257 whose every reading inside the call succeeds, so
  the compiler declines them (why was not looked into; a `Rec` that never uses its name is not it, 340 compiled
  terms of a 1500-term sample hold one). No reading of the draw met a `Rec` with an empty parameter list and no
  lambda under it. Read with the own name as a closure, 43 of the 141 are read with no cycle,
  73 fail the hop check and 25 have a cycle. The other 3757 are declined and typed only at a higher count than their own (the
  term answers a function; 1401 of the 6100 are typed only at a higher count too and compile at that arity,
  1177 through the `Rec` expansion, which takes its binders into the entry's chain where the body is a bare `Rec`,
  and 224 specialised). Each was tried again eta-expanded to the count that types it,
  `(lam (e1 .. ej) (T e1 .. ej))`, through the same pipeline and gate: 3282 are `Accepted` and well typed at the
  fragment's arity, 475 are declined (by the last decline inside the attempt: 264 at a nested own name, 74 at the
  hop check, 42 at an under-applied `Rec` head, 95 with none). All 116 such terms of the h2 templates are
  `Accepted` eta-expanded. Nothing is built: the engine compiles a term at the arity its fragment has and
  interprets a call with any other argument count (`PARKED.md`, "A term that answers a function is not compiled
  at the count it is called with").
  The one m1 template of e1 that fails the hop check and is declined (f5) is `eta-expanded-param/rec-flat/rec-flat`,
  the declined template of an earlier bullet of this section: each of the 45 other templates of the sites
  `param-called-flat` and `eta-expanded-param` that hold that `Rec` is `Accepted`, the 35 whose own reading fails or
  declines through an expansion, and this one holds the expansion's own eta redex.
  What declines the 257, and a family typed by construction (h2 to h4, 2026-12-19; run
  `2026-12-19-grouping-h1-typed`, probe `docs/runs/2026-12-19/patches/grouping-h-probe.patch`, tables by
  `docs/runs/2026-12-19/scripts/h_tab.py`; the typed draw of t3 again, 10320 distinct terms counted without the h2
  templates before it, and the compiler's decline point named). All 257 hold a comparison used as a value:
  `jit/compile.rs#build_node` takes `lt`, `le` and `eq` only as an `if`'s condition (`PARKED.md`, "A comparison
  as a value is outside the compiled fragment"); no row of `docs/runs/2026-12-11/census-fr.tsv` holds one. Family t4
  builds each term from a type (an integer or an arrow; a lambda or `Rec` of k binders takes k arrows), so
  under- and over-application, a function handed on and an own name used as a value arise typed: all 20000 draws
  are well typed, 17682 distinct terms beyond the 566 the t3 draw before it already gave. Of them 8688 are well typed and `Accepted` (2758 as written, 5346
  specialised, 104 and 480 through the two expansions) and 8 `NotCovered`; 5165 are well typed at their own count
  and declined, by the first decline of the term's own reading, else the compiler's: a comparison as a value 3306
  (three of the family's eight operators are comparisons), a nested own name 1031, an under-applied `Rec` head
  513, the entry's own name 299, the hop check 16; and 3821 are typed only at a higher count and declined, of which
  2571 are `Accepted` eta-expanded, 3 `NotCovered` and 1247 declined. Of the 513 all but one also meet a
  comparison as a value (425) or an own name in the same call; the one fails the hop check. The nested own names (h3): read with the
  name as a closure, 579 of the 1031 are read with no cycle, 252 with one, 151 fail the hop check and 49 stop at
  an unread call (t3: 43, 25 and 73 of the 141). In the 579 the name is a plain value at the `Rec`'s own level
  (an argument, a result, a bound value) in 307, used under an inner binder in 193, both in 66, and over-applied
  in 13 (2 of those under an inner binder too). None was compiled: the compiler has no read for the own name (`build_read` answers nothing below
  `capture_base`), so compiling them is the `Read::SelfRef` of `PARKED.md`, "A `rec`'s self binder as a value",
  through the IR, the lowering, the decompiler and the gate, not a probe.
  With comparisons 2% of t4's value operators (j2, 2026-12-19; run `2026-12-19-grouping-j2-t4-cmp2`, probe
  `docs/runs/2026-12-19/patches/grouping-j-probe.patch`, same tables), the own names are the first cause: of 18296
  distinct terms 12638 are well typed and `Accepted`, 15 `NotCovered`, 4046 typed only at a higher count and
  declined (3566 `Accepted` eta-expanded), and 1596 well typed at their own count and declined: 936 at a nested own
  name, 268 at the entry's, 255 at a comparison as a value, 135 at an under-applied `Rec` head, 2 at the hop check.
  1180 of the 1204 own-name terms meet no other decline in the call. Read with the name as a closure, 487 of the
  936 have no cycle (the name a plain value in 261, under an inner binder in 160, both in 54, over-applied in 12),
  261 have one, 126 fail the hop check and 62 stop at an unread call. The design for those is
  `docs/superpowers/specs/2026-12-19-self-ref-design.md`.
  Of the 4046 typed only at a higher count, the 480 that eta-expansion leaves (474 declined, 6 `NotCovered`; m2, same run;
  `docs/runs/2026-12-19/scripts/m_eta.py`) end at an own name in 403 (read with the name as a closure: 217 with no
  cycle, 117 with one, 69 fail the hop check), hold a comparison as a value in 70 of the other 77 (28 of them at an
  under-applied `Rec` head, 2 at the hop check), and 7 are neither (5 with no decline logged, 2 at the hop check).
  The family is now a pinned test in `main` (l1, 2026-12-19): `crates/tatic/src/gate/tests/typed_family.rs` draws
  2000 terms at one seed, 1918 distinct, and pins in `crates/tatic/tests/golden/typed_family.txt` what the pipeline
  answers for each beside what the term holds, read from its shape
  (those tags were removed by t3, below): an own name other than as an exact call at its
  own level, a comparison as a value, or a type only at a count past its own binders ("answers a function"). 1352
  are `Accepted`, 3 `NotCovered`, 563 declined, and every declined term carries at least one of the three tags (373
  only the last). A tag is a reading of the shape, not the cause: 45 `Accepted` terms carry one too. The answer
  pinned is the gate's verdict, before the engine's own sample check. It is `#[ignore]`d (about four minutes; runs `2026-12-19-l1-typed-family-record` and
  `-record-check`, the second a record then a check that repeated every count).
  The design's first risk is answered by a throwaway spike (k1, 2026-12-19;
  `docs/superpowers/spikes/2026-12-19-k1-self-ref-spike.patch`, run `2026-12-19-spike-k1-all`): with the own name
  rebuilt from local 0, 451 of the 487 terms are `Accepted`, 32 are declined by the compiler (each holds a comparison
  as a value), 4 are `NotCovered` at the gate's work budget, none is `Rejected`; with the word mis-built two ways the
  gate rejects each of the 11 terms it is handed, of the first 12 (run `2026-12-19-spike-k1-control`). Run over all
  451 (k2, runs `2026-12-19-spike-k2-*`), five ways of mis-building the word are each `Rejected` on the same 437 and
  `Accepted` on the same 14, where the word looks unused (2 read by hand, the rest by the grid); 118 of the 451
  trap at every grid point, so the gate alone vouches for them; and with the spike on, the crate's tests, the
  census replay and the church-bv suite are unchanged. The numbers are in the design's "Spike" section.
  Of those 78464 the first hop check fails on 5172 with the two rules on (5.2% of all), 7264 with them off
  (7.4%) and 12680 with no scan (12.8%); the retry rescues 288 (5.6% of those), 2380 (32.8%) and 7796 (61.5%),
  and 73580 end read in every arm. So the scan and its rules decide how many readings need a reread, not how
  many end read. (The retry counts in these bullets take every logged line; the
  lower numbers in the commits before this one, 286, 2374, 7789 and 3623 among them, missed the few lines printed on a test's own line.)
- The over-budget terms at larger budgets (x4, 2026-12-18; run `2026-12-18-grouping-x4-budgets`, the j probe with the
  gate's budget from `TATIC_X_BUDGET_LOG2`, under the retry arm so `m1gen-2-86` is read): through their expansion
  `m1gen-2-86` is `Accepted` at 2438662 work (1.16 times the cap of 2^21) and `m1gen-2-208` at 4263842, both
  within 2^23; `m1gen-1-374` is `NotCovered` at 2^23 and `Accepted` at 11846131 within 2^25. `m1gen-1-943` is
  `NotCovered` at each of them before any work (the cycle, below). As written, without the expansion, `m1gen-2-208`
  takes 5642064 and `m1gen-2-274` 2447729. The whole pass over the 12 expansions took 75 s at 2^23 and 84 s
  at 2^25 (wall, one thread, the machine shared), peak commit 972 MB. The cap was not changed (`PARKED.md`, "A gate
  budget of 2^25").
- Why `m1gen-1-943`'s calls form a cycle (v3, 2026-12-18; the patch's `vcyc` print, in `2026-12-18-grouping-v2-arm4`):
  the position the check names, 2, is a lambda of one parameter, not a `Rec`, in a table of three such lambdas (four
  in the larger of the two modules the probe compiles for it); the module's two `Rec`s (three in the larger) are
  other positions. Read from the term, not
  traced: a let-bound lambda applies its parameter to closures that capture that parameter and call it again, so
  the closures call each other through the class. That is not the trigger of `PARKED.md`, "Real recursion stays
  cyclic under every class" (a census term, a cycle whose source is a `rec`): the term is generated, and the
  position named is no `rec`.

- The compiler names why it declines (q1, 2026-12-20): `Decline::Outside` carries a cause
  (`crates/tatic/src/jit/shape.rs#Why`, eleven of them then), the first one the gate's reading or the builder met, and of
  the pipeline's attempts the cause of the first to get furthest; the gate's `NotCovered` text for a term outside its
  reading names the same cause, and the census replay writes it in a `NotCompiled` row. The typed family's 563
  declined terms (`crates/tatic/tests/golden/typed_family.txt`, recorded and checked again in run
  `2026-12-20-q1-family-record`) split: 228 at a value that may be a number or a closure (`Kind`), 184 at an
  under-applied `Rec` (`ShortRec`), 128 at an own name as a value (`OwnName`), 19 at a comparison as a value
  (`CmpValue`) and 4 at a closure call that may reach a closure of another width (`Width`). The cause is the first met, not the only one: of the 162 declined
  terms that hold an own name, 128 stop at it and 34 at another cause first.
- The entry's own name by an eta wrap (r3 spike, 2026-12-20; `docs/superpowers/spikes/2026-12-20-r3-entry-wrap-spike.patch`
  on the k2 spike's build, table `docs/runs/2026-12-20/r3_wrap.tsv`, runs `2026-12-20-spike-r3-build2` and
  `2026-12-20-spike-r3-arms`): each of the 268 well-typed terms declined at the entry's own name was wrapped as
  `(lam (x1 .. xn) (R x1 .. xn))`, one `Eta` step back to the term checked for all 268, and tried after every other
  attempt had declined. 127 are `Accepted` (119 from the wrapped term as it is, 8 through its `Rec` expansion), 86
  `NotCovered` at a call cycle and 55 declined (9 at a comparison as a value, 46 by the reading, its cause not
  logged: the spike's build is older than the causes). With the wrap off all 268 decline; with the word built from
  the next position the 127 are `Rejected`. On the k1 grid 54 of the 127 equal `eval` at every point and 73 trap at
  some point, 42 of them at every point, so the gate alone vouches for those; no disagreement was seen (`eval` is
  asked at a term's first trapping point only, and a trap on both sides counts as equal). Not run on the spike's
  build: the crate's tests, the census replay, a repeat of the arms.

- The gate's source reading names its cause from the same list, and the family's golden splits by cause alone (t2,
  t3, 2026-12-20): `crates/tatic/src/gate.rs#source_fn` returns a `Why` where it returned `None`, so the second
  `NotCovered` text that says a position is outside a reading ends in it, and the list gains a twelfth cause, a row
  the target's table lacks (`Row`), which that reading alone gives. The family's test no longer reads a term's shape
  for itself (the tags "answers a function", "own name", "comparison as a value" are gone with the function that
  made them): a line of the golden is the pipeline's answer, and a `NotCovered` line carries the gate's text with
  each number written `N`. Recorded in run `2026-12-20-t23-suite-family` and checked in `2026-12-20-t3-family-check`:
  of 1918 distinct terms 1352 are `Accepted`, 563 declined by cause as above, and the 3 `NotCovered` are all over the
  gate's work budget, none outside a reading.

- The 46 are a call that may reach a closure of another width (t4, 2026-12-20): the r3 spike carried onto the
  causes (`docs/superpowers/spikes/2026-12-20-t4-entry-wrap-on-q1-spike.patch`, runs `2026-12-20-t4-build` and
  `2026-12-20-t4-armb`, rows in `docs/runs/2026-12-20/t4_causes.tsv`) answers the 268 terms as before, term by term
  (127, 86, 55). Of the 55 the wrapped attempts stop at `Width` for 46 and at `CmpValue` for 9, the same 9; for 6 of
  them the wrapped term as it is stops at `ShortRec` and its `Rec` expansion gives the cause counted. The cause the
  pipeline reports is not that one: the attempts before the wrap decline first and as far (`OwnName` for 52, `CmpValue`
  for 2, `ShortRec` for 1), so the earliest-of-the-furthest rule names them. Only the wrap-on arm was rerun.

- The width crossing looks like the term's own, not the wrap's, for 41 of the 46 (u4, 2026-12-20; no run, a count over the
  sources in `docs/runs/2026-12-20/t4_causes.tsv` by `docs/runs/2026-12-20/scripts/u4_uses.py`): 41 call the entry's
  own name with fewer arguments than it has parameters (`(rec f3 (v1 v2) (let (v4 (f3 v2)) (add v2 v1)))`), and none
  of the other 222 terms does (127 `Accepted`, 86 `NotCovered`, 9 `CmpValue`). The other 5 (rows 80, 108, 186, 188,
  257) only pass the name on as a value, as 126 of the 127 `Accepted` terms do, so that use alone does not separate
  them. The short call and the full calls call one `Rec` at two lengths, which the wrap leaves as it found: an
  inference here, confirmed by the run of v3, below. Two more causes of the gate got
  a test of their text (u3: a condition that is no comparison, and an own name as a value, which the reading of the
  whole term names before any position's), and `Why::Misfit` has none: four fragments numbered otherwise than the
  gate numbers them were `Rejected(Pairing)` before the source reading ran. A fifth, a function position past the
  entry's, panicked in `CompiledFragment::sources` (an index out of range) instead of being rejected; the builder makes
  no such fragment (fixed in v2, below). A decline at a condition is now spelled `ensure(ok, why)` everywhere (u2).

- The short call is the cause for the 41, and a class that mixes the name with a lambda for the other 5 (v3, v4,
  2026-12-20; run `2026-12-20-v3-variants` on t4's spike exe with the wrap on, rows in
  `docs/runs/2026-12-20/v3_variants.tsv`, terms made by `docs/runs/2026-12-20/scripts/v3_variants.py`). The 46 terms
  unchanged decline at `Width` again. With each short call `(f a)` written `(lam (w) (f a w))`, so every call of the
  name is full, none of the 41 stops at `Width`: 22 are `Accepted`, 17 `NotCovered` at a call cycle, 2 declined at a
  comparison as a value; with the short call cut to `(lam (w) 0)` it is 32, 7 and 2. In each of the other 5 the name
  is one arm of an `If` inside an inner `Rec` (under a `Let` or a second `If` in two), the other arm a lambda of the
  name's own parameter count (the body of a `Let` in all five), and the result is called at that count. With that lambda replaced by the name 4 are `Accepted` and 1 is `NotCovered` at a cycle;
  with the name replaced by `(lam (w1 w2) 0)` all 5 are `Accepted`; with it written `(lam (w1 w2) (f w1 w2))` all 5
  are `NotCovered` at a cycle. So the name alone in the class passes and so does a lambda in its place, and the two
  together stop at `Width` though both take the call's count (traced in w2, below).
  The 7 of the 41 that also use the name bare keep `Width` under either change of the bare use alone, as their short
  calls remain. One run, no repeat; the exe is the t4 build, older than t2, t3 and u2, none of which changes an answer.
  The gate now rejects, as `Rejected(Pairing)` and before it reads by position, a fragment with a function past the
  entry's position or two functions at one position (v2; `a_position_past_the_entry_or_held_twice_is_rejected` in
  `gate/tests/gate_shapes.rs`): the first panicked, and the second was read as its last function alone while the
  module printed both (inference from `sources` and `records`, which overwrite; no fragment like it was gated before
  the fix).

- The mixed class is the scan's count asked of a result's shape, on `main` and not the spike's alone (w2,
  2026-12-20; no recorded run, six probe terms through `reach::closures` and one prototype, both reverted). A term
  with no own name as a value declines the same way: `(lam (x) ((lam (g) ((lam (v) (if (le v 0) g (lam (a b) 0))) x 1
  x)) (lam (n m) m)))` was `Width`, a row of `each_cause_of_decline_is_named_by_the_reading_and_by_the_compile_attempt` until x1
  (`gate/tests/gate_reach.rs`); with `g` in both arms, or a lambda in both, it is read. The result node says two (the
  call's two arguments left over), and the closure bound to `g` takes it through `g`'s node; the lambda arm takes
  `scan.rs#resolve` of that count and the body, and an `If` with a leaf that is no lambda has no chain there, so it
  reads one. Two readers of one node's value disagree. Prototype, negative alone: handing the node's value down the
  `If` and resolving at each lambda leaf reads the two forms whose arms are direct, breaks one read today (a lambda
  arm beside a lambda that is a `Let`'s body, which the scan reads at one: a call short of the let head's whole chain
  says `1` to its result), and fails `an_if_with_a_rec_leaf_takes_the_chain_its_leaves_share`. The five terms have
  the lambda under a `Let`, so they need that second rule moved too. Both are built in x1, below.

- Eta-expanding every short call of a `Rec` takes 120 more of the family's 1918 terms, 118 of them by giving the entry
  more parameters (w3, read again in y2, below; 2026-12-20; runs
  `2026-12-20-w3-family-terms` and `2026-12-20-w3-eta-rerun`, a probe test not committed, rows in
  `docs/runs/2026-12-20/w3_eta.tsv`, terms by `docs/runs/2026-12-20/scripts/w3_eta.py`). Of the 563 declined terms
  183 hold a short call by name or of a literal `Rec` head (168 of the 184 `ShortRec`, 15 of the 128 `OwnName`, none
  of the others). With each written `(lam (w) (HEAD a w))`, 120 are `Accepted` (119 from `ShortRec`, 1 from
  `OwnName`), which would move the family from 1352 to 1472 `Accepted`; 32 decline at `OwnName` (18 of them were
  `ShortRec`: some already held an own name as a value, which the short call declined ahead of, as rows 165 and 529
  do; in the rest the expansion itself puts the name of a `Rec` inside a lambda of its body; the two were not
  counted apart), 24 at `Kind`, 6 at `CmpValue` and 1 at `ShortRec` still. The rewrite is on the source text, by
  name: a `Rec` reached through a variable is not seen, and of the 16 `ShortRec` terms it leaves alone 15 are a `Rec`
  that returns a lambda or is itself returned and 1 (row 1291) a `Rec` whose body calls a plain lambda short. One run.

- Every value that reaches a node reads the node's one count (x1, 2026-12-20; run `2026-12-20-x1-suite-family-record`).
  The walk hands a node's value down an `If` to both arms and each lambda makes its count of it (`scan.rs#resolve`,
  now of a lambda alone; `leaf_chain` and the `If` case are deleted), and a lambda head called short of its chain
  hands its context to the node of the rest of the chain (`scan.rs#part`), which the walk gives the lambda that call
  returns. The term w2 pinned is read, with seven more of its shape
  (`gate/reach/tests.rs#a_lambda_beside_a_variable_takes_the_nodes_count`); a lambda of three binders beside a `Rec`
  of two, called with two arguments, now passes the hop check and stops at the kind check
  (`an_if_with_a_rec_leaf_takes_the_chain_its_leaves_share`). Nothing measured moves: the crate's tests pass, no
  golden changes, and the family's golden is re-recorded identical, its 4 `Width` terms included (y3: none is the
  mixed class; rows 807 and 1566, read by hand, are a `Rec` a function returns, called short). The five spike terms
  and the census replay were run after (a2, a3, below); the template corpora were not.

- 118 of the 120 are entries that return a function, not short calls the pipeline cannot rewrite (y2, 2026-12-20; a probe
  of each attempt's cause, not committed and not a recorded run, over the 183 terms of `docs/runs/2026-12-20/w3_eta.tsv`).
  `specialise.rs#expand_recs` already rewrites a literal `Rec` called short, as `((lam (x1 .. xn) (R x1 .. xn)) e ..)`
  with the arguments outside, and for 142 of the 168 `ShortRec` terms that form is built and then declined at `Kind`:
  the short call is the entry's result, so the entry answers a closure. w3's form, `(lam (w) (R e .. w))`, puts the
  new binder in the entry's chain where the call is the entry's result, so the entry takes one more parameter and
  answers a number: 118 of its 120 `Accepted` terms are that (all 118 a literal head; in 32 every argument is a
  variable, a literal or a lambda, in 86 one is a call or an `If`), and 2 are a short call inside the term. So what
  w3 sized is whether an entry whose result is a function is compiled at its type's count, as an entry whose body is
  a bare `Rec` already is; a short-call step alone would take 2. With the arguments inside the new lambda they are
  evaluated at the call, not before it, so that form is no `Eta` step the checker has (its redex is a `Rec` applied
  to the binders alone).

- An expansion that declines is specialised once, and 38 more of the family's 1918 terms are `Accepted` (z1,
  2026-12-20; runs `2026-12-20-z1-suite-family-record` and `2026-12-20-z1-family-terms`, the 38 in
  `docs/runs/2026-12-20/z1_moved.tsv`, classed by `docs/runs/2026-12-20/scripts/z1_tab.py`). `compile_expanded` now
  runs `specialise` on an expansion the compiler declines, checks that trace, and compiles the result: the βv policy
  contracts each wrapper `((lam (x1 .. xn) (R x1 .. xn)) v1 .. vk)` whose arguments are values to the lambda of the
  binders left, which, as the entry's result, joins the entry's chain. No new step kind and no test of where the
  wrapper stands (the policy moves a variable, a literal, a closed lambda or `Rec`, and a capturing one used once
  outside any lambda left unapplied): the equivalence is a third checked trace, from the expansion to the term compiled. The family's
  golden moves from 1352 to 1390 `Accepted` and from 184 to 146 `ShortRec`, nothing else. Of the 38, 30 are an
  entry whose result is a literal `Rec` called short on values (of the 35 such rows of `w3_eta.tsv`; the other 5,
  rows 1159, 1533, 1988, 1624 and 1822, did not move: w3's rewrite left the first three at `OwnName`, and in the
  last two a lambda or `Rec` argument holds `x`, which the policy may leave in place, an inference not checked), 4 are that with an argument the specialiser first reduces to a value (a `Let` of a
  variable, an `If` on a literal, a lambda called on literals), and 4 are short only by the `Rec`'s whole chain, its
  body ending in a lambda (`(lam (x) ((rec f3 (v1 v2) (lam (v4) 0)) x x))`, three binders and two arguments), which
  w3's probe, counting the written parameter list, did not list. y2 estimated 32; of the 120 terms
  w3's rewrite took, 34 are among the 38 and 86 stay declined, most with an argument that is a call or an `If` the
  policy does not move (a checked step that expands the entry itself would be needed; not built, `PARKED.md`, "An
  entry that answers a function is compiled at its own count"). The crate's tests pass with one added
  (`jit/compile/tests.rs#an_entry_that_returns_a_rec_called_short_on_values_takes_the_binders_left`).

- x1 takes the five mixed-class terms of the spike and no other of its rows, and neither x1 nor z1 moves a census
  verdict (a2, a3, 2026-12-20; runs `2026-12-20-a23-build`, `2026-12-20-a23-arms` and `2026-12-20-a2-spike-x1`,
  scripts `docs/runs/2026-12-20/scripts/a23_build.sh`, `a23_arms.sh` and `a2_build_run.sh` beside it). The t4 spike
  carried onto x1 (`docs/superpowers/spikes/2026-12-20-a2-entry-wrap-on-x1-spike.patch`: one conflict, the spike's
  own-name read in `gate.rs#read_var` put on the `Result` the reading returns since t2) answers v3's 164 rows as
  the t4 build did but for five (`docs/runs/2026-12-20/a2_spike_x1.tsv`, by `docs/runs/2026-12-20/scripts/a2_tab.py`):
  rows 80, 186, 188 and 257 as written are `Accepted` (`BOTH-DIVERGE` in the table: the module diverges at some grid points and the evaluator was
  confirmed diverging), and row 108 is `NotCovered` at a call cycle, the outcomes v4 got by writing the name in place of the
  lambda. The 41 short-call terms still decline. One run, no repeat. The census
  (`docs/runs/2026-12-11/census-fr.tsv`, 1806 rows) replayed by a build before x1 (382112ef, the commit the
  worktree `replay-ab` was made at), at x1 (03e8a6c6) and at z1 (the test exe of run
  `2026-12-20-z1-suite-family-record`, copied), through the pipeline, and by the first two as written: every verdict and reason is the same in each pair,
  and one row differs at all, a term installed specialised whose gate work fell from 109407 to 98516 and whose
  module from 483 to 397 bytes under x1 (not read further). The first build of the spike compiled nothing: three
  worktrees built in turn into one target dir, and cargo judged the third fresh from the second's output though
  its sources differed, so its exe held no spike test (`running 0 tests`); rebuilt after touching `lib.rs`. The two
  replay exes before it were each compiled (their logs show it, and the exes differ). The replay outputs were in a scratch folder and are not tracked.

- On the template corpora x1 moves no verdict and z1 takes 30 more (b2, 2026-12-21; run `2026-12-21-b2-templates2`,
  rows that differ in `docs/runs/2026-12-21/b2_templates.tsv`, by `docs/runs/2026-12-21/scripts/b2_tab.py`). The
  1079 h2 and 3312 m1 templates, their generators lifted from `docs/runs/2026-12-17/patches/grouping-s-probe.patch`
  into a throwaway test (`docs/runs/2026-12-21/scripts/b2_extract.py`; 3511 distinct terms), went through the
  pipeline replay on the three exes of a3. Before x1 and at x1: 3906 `Accepted`, 367 declined at `Width`, 82 at
  `Kind`, 36 at `ShortRec`, the same rows; 56 `Accepted` rows have a smaller module under x1, 50 of them with less
  gate work and 6 with more. At z1 30 of the 36 `ShortRec` rows are `Accepted`, all h2 templates, and nothing else moves. Few are
  an entry that returns a function as written: the `Rec` is called short directly, through a `let`, through a
  lambda's parameter (`(lam (x) ((lam (g) (g x 1)) (rec f (a b c) ..)))`) or as the result of a lambda that
  returns it, and specialising the expansion brings the wrapper to the call. The first run (`2026-12-21-b2-templates`) replayed nothing: the replay asserts each row's hash, which the
  dump lacked, and every row panicked; the hashes were taken from those assertions (`b2_hashes.py`).

- z1's second attempt costs the compile pipeline 15% more instructions over the typed family, counted over the whole
  test process, and is made 330 times over its 1918 terms (b3, 2026-12-21; runs `2026-12-21-b3-build` and `2026-12-21-b3-counts`, scripts
  `docs/runs/2026-12-21/scripts/b3_ed.py`, `b3_build.sh` and `b3_count.sh`; a temporary switch and counter in
  `compile_expanded`, reverted). The family's distinct terms went through `compile_specialised_why` alone, no gate,
  in one test process: with the attempt on, 1393 compile and 330 second attempts are made (a term can make two, one from
  its specialised form and one from itself; 38 more terms compile); off, 1355 compile. Retired instructions, three runs a batch, batches in the order on, off, on, off, best
  of each: 11.725 G, 10.231 G, 11.659 G, 10.136 G, so on is 14.6% and 15.0% over the off batch after it (1.49 and
  1.52 G, 4.5 to 4.6 M a second attempt, which includes compiling the 38 it takes). Runs of one batch spread 0.2% at
  most and the two batches of an arm differ by 0.6% and 0.9%, far under the effect. The count is the whole test
  process, generation and start-up included, so the pipeline's own ratio is a little higher. It is a count, not a
  time; run directly once, untimed, the test took 3.67 s on and 3.21 s off, beside about 170 s for the pinned family
  test, most of which is the gate.

- The six templates z1 leaves at `ShortRec` are ill-typed, and no cheap test found predicts a second attempt that
  fails (c3, c4, 2026-12-21; run `2026-12-21-c34-probes`, a temporary probe, `docs/runs/2026-12-21/scripts/c34_ed.py`
  and `c34_run.sh`, reverted; tables `docs/runs/2026-12-21/c3_six.tsv` and `c4_attempts.tsv`). The six are one shape:
  the `Rec` of three binders called on one argument, the result bound to `h`, and `(add (h 1) (h 2))`, which adds two
  functions, ill-typed at any count; the probe asked `typing::well_typed` at one, two and three parameters and none
  is typed, so the engine, which asks it of the source before installing, would refuse them. Of the family's 330 second attempts, 292 fail: in 140 the specialiser finds no
  step (the cost is its size and free-variable tests, its import, and the fold and spine scans), and in 152 it takes steps and the result still declines. The test
  tried, whether the expansion holds a wrapper applied to an argument (an eta redex of the expansion's trace as the
  function of an application, matched by hash), is false for 42 attempts, none of which
  compiles, and true for 288, of which 38 compile: it would skip 42 of the 292, so it is not built. A test narrow
  enough to skip more (the wrapper as the entry's result) would lose most of b2's 30 templates, few of which return
  a function as written: an inference from b2's reading, not measured. The run's headline says 5 rows and 329
  attempts, one short each: a test's first printed line shares the harness's header line, which the script's count
  missed; the tables hold 6 and 330.

- 379 of the family's 525 declined terms are entries that answer a function, and a second attempt that takes steps
  and fails keeps its cause (d2, d3, 2026-12-21; run `2026-12-21-d23-probe`, a temporary probe,
  `docs/runs/2026-12-21/scripts/d23_ed.py` and `d23_run.sh`, reverted; one row a term in
  `docs/runs/2026-12-21/d23_family.tsv`, by `d23_tab.py` beside them; the pipeline alone, no gate, so the 3
  `NotCovered` terms count as compiled). Every one of the 1918 terms is typed (`typing::well_typed` at one to six
  parameters); the count a term is typed at, less its written parameters, says what its entry answers. Declined and
  answering a function of one or two more parameters: 224 of the 228 `Kind`, 129 of the 146 `ShortRec`, all 4
  `Width`, 22 of the 128 `OwnName`; declined and answering a number as written: 12 `ShortRec`, 99 `OwnName`, all 19
  `CmpValue`; the other 16 are typed at every count from their least (a result never forced to a number). Of the
  1393 that compile, 1278 answer a number as written, 85 a function (compiled at the higher count) and 30 are typed
  at every count. So the family's loss to a short call that is not also an entry answering a function is 12 terms
  (17 with the 5 `ShortRec` typed at every count), each of the 12 also stopping at `OwnName` or `CmpValue` in its
  attempts, and the parked entry step (`PARKED.md`, "An
  entry that answers a function is compiled at its own count") is sized at up to 357 (`Kind`, `ShortRec` and
  `Width`), an upper bound: no rewrite was run, and 15 of the 357 also stop at `OwnName` or `CmpValue` in their
  attempts. The probe's raw output is kept as `d23_out.txt` in the run's folder. The 330 second attempts come from 212 terms. By the expansion's own
  decline and the attempt's result: `Kind` 254 (115 no step, 101 `Kind` again, 38 compile), `OwnName` 66 (23 no
  step, 37 `OwnName` again, 6 `Kind`), `CmpValue` 10 (2 no step, 8 `CmpValue` again). Every attempt that compiles
  follows a `Kind` decline; skipping the attempt after any other decline would skip 76 of the 292 that fail and lose
  none here (built as e3, below).

- With the second attempt skipped after a cause other than `Kind`, no answer moves (e3, 2026-12-21; runs
  `2026-12-21-e3-kind-only` and `2026-12-21-e3-family`, `docs/runs/2026-12-21/scripts/e3_run.sh` and `e3_fam.sh`).
  `compile.rs#compile_expanded` no longer specialises an expansion that stops at a cause other than `Kind` (a
  value that may be a number or a closure); a decline with no cause (too large, the table cap) is tried as before.
  As first built (the attempt only after `Kind`) the pinned family passes with its golden unchanged, and the 4391
  templates of b2 replay with every row equal to z1's (the run's headline compares hash, verdict and reason; the
  whole files were compared by hand and are equal). The form kept differs from that only where an expansion
  declines with no cause, where it does what z1 did; the suite and the family were rerun on it (run
  `2026-12-21-e3-suite`). By d2's count that skips 76 of the family's 330 attempts (counted in g4, below).

- An entry wrapped in the source to its typed count is `Accepted` for 340 of the 357 (e2, 2026-12-21; run
  `2026-12-21-e2-eta-wrap3`, a test-only probe, `docs/superpowers/spikes/2026-12-21-e2-entry-typed-wrap-probe.patch`;
  table `docs/runs/2026-12-21/e2_wrap.tsv`, by `docs/runs/2026-12-21/scripts/e2p_tab.py`). For each of the 464 terms
  typed at exactly one count, above their written parameters (454 by one, 10 by two), the probe answers `(lam (w1 .. wn) (E w1 .. wn))` as the family
  test answers a term. Of the 224 `Kind`, 220 are `Accepted` and 4 stop at `CmpValue`; of the 129 `ShortRec`, 116
  are `Accepted`, 9 stop at `OwnName`, 3 at `ShortRec` and 1 at `CmpValue`; the 4 `Width` are `Accepted`; the 22
  `OwnName` stay; the 85 already compiled stay `Accepted`. None is `Rejected` or `NotCovered`, and each wrapped term
  is typed at that count alone (the first run's headline says 463 rows: one line shared the harness's). This is the gate's verdict on the wrapped term, not an install: the engine proves a
  statement about the source term, and the wrapped term is no step of `spec_check` away from it (`Eta` takes a
  literal `Rec` at its own binder count; the equality holds only under full application). So the measurement sizes
  the parked step (`PARKED.md`, "An entry that answers a function is compiled at its own count"; since decided
  against as "Eta at the entry as a checked step") and does not
  remove its trusted step.

- On today's main the own-name spike takes 44 of the family's 128 `OwnName` terms, and the entry wrap 9 more (the
  resurvey of the self-reference decision, 2026-12-21; runs `2026-12-21-pk1-arm0`, `2026-12-21-pk1-arm1b-2` and
  `2026-12-21-pk1-arm3-wrap`, arms 0, 1 and 3 of the driver, whose rows were not kept (the spike's worktree was
  reset; the raw folders hold them); the k1 spike ported to main,
  `docs/superpowers/spikes/2026-12-21-k1-self-ref-on-main.patch`, with the per-term dump of
  `2026-12-21-family-dump-hook.patch`, and `2026-12-20-a2-entry-wrap-on-x1-spike.patch`, which applies to main as it
  is, with its wrap on; driver `docs/runs/2026-12-21/scripts/p_arm.sh`; the 138 terms that are `OwnName` or move, in
  `docs/runs/2026-12-21/p_k1_moved.tsv`, by `e2p_tab.py`). Of the 128, 101 are entries with a root lambda, whose
  own name is a nested `Rec`'s, and 27 have a root `Rec`. With a nested own name read as a value: of the 101, 43 are
  `Accepted`, 27 are `NotCovered` at a call cycle, 17 stop at `Kind`, 13 at `Width` and 1 at `CmpValue`; of the 27,
  one is `Accepted` and 26 stay. Nine `ShortRec` terms also move (6 `Accepted`, 3 `NotCovered` at a cycle), and a tenth only with the wrap. With the
  entry's `Rec` wrapped as well, 9 of the 26 are `Accepted`, 9 are `NotCovered` at a cycle and 8 stay `OwnName`
  (read in g3, below). `Accepted` in the family goes 1390, 1440, 1449. No term is `Rejected` and no builder bug fires in
  any arm; as in the spike of 2026-12-19, `Accepted` is the gate's verdict and was not compared with `eval`.

- None of the eight terms left at `OwnName` stops at an own name once its entry is wrapped (g3, 2026-12-21; run
  `2026-12-21-g3-eight`, the a2 patch with its wrap on and each wrapped attempt's own decline printed,
  `docs/runs/2026-12-21/scripts/g3_ed.py` and `g3_run.sh`, reverted; table `docs/runs/2026-12-21/g3_eight.tsv`).
  The spike reports the earliest attempt's cause, which is the unwrapped entry's `OwnName`. The wrapped term itself
  declines at `Kind` in three (rows 4, 138, 841: each entry answers a function, read from its source), at `Width` in four (rows 135, 319,
  886, 1244: each calls the entry's own name short, read by hand) and at `CmpValue` in one (row 1313). So the
  first decline of each wrapped term is no own name; whether one would follow once that cause was taken was not
  tested (rows 135, 138, 319 and 1244 also hold the name as a plain value), and the templates were not run.

- e3's skip saves 7% of the compile pipeline's instructions over the family (g4, 2026-12-21; run
  `2026-12-21-g4-skip-counts`, `docs/runs/2026-12-21/scripts/g4_ed.py` and `g4_run.sh`, counts in
  `docs/runs/2026-12-21/g4_counts.tsv`). As in b3 the pipeline alone, counted over the whole test process, best of 3
  a batch on CPU 4, in the order skip, without, skip, without: 10,994,107,953; 11,801,369,739; 11,002,935,651;
  11,858,979,241. The skip is 6.8% and 7.2% under the batch after it (0.81 and 0.86 G; batches of one arm differ by
  0.1% and 0.5%); 254 second attempts are made against 330, and 1393 terms compile in each arm. That is 10.6 to 11.3 M
  an attempt skipped, against b3's 4.5 M for the average attempt: so the attempts after `OwnName` and `CmpValue` look the
  dearer ones (an inference: b3 was counted on an earlier tree). A count, not a time.

- A design that takes the entries that answer a function with no new step kind is drafted in
  `docs/superpowers/specs/2026-12-21-applied-entry-design.md` (g2, 2026-12-21): the pipeline may start from the
  term applied to its call's arguments.

- **Every entry wrapped to its least typed count: 1737 of the 1918 are `Accepted`, the second attempt moving none**
  (i3, 2026-12-21; run `2026-12-21-i3-applied-z1b`, `docs/runs/2026-12-21/scripts/i3_ed.py`, `i3_run.sh` and
  `i3_tab.py`, rows in `docs/runs/2026-12-21/i3_applied.tsv`; the run `2026-12-21-i3-applied-z1` before it failed
  in its edit script and ran nothing). Each term's outcome as written and wrapped in the source,
  `(lam (w1 .. wn) (E w1 .. wn))`, at the least count it is typed at (0 to 6 searched, 1 to 3 found), with z1's second attempt and with
  it removed. 1872 terms are typed at one count, 14 at five and 32 at six; the count is the written parameters for
  1444 terms, one more for 464 and two more for 10 (e2's 464 are 454 of the first and the 10; the other 10 are typed at five
  counts). Wrapped, 1737 are `Accepted`, 138 stop at `OwnName`, 25 at
  `CmpValue`, 15 at `ShortRec` and 3 are `NotCovered`, the same in both arms; as written 1390 are `Accepted` with the
  second attempt and 1352 without. The 1444 terms that write their count keep their answer under the wrapper, a root
  `Rec` included (1304 `Accepted`, 106 `OwnName`, 19 `CmpValue`, 12 `ShortRec`, 3 `NotCovered`). Of the 474 that
  write fewer, 433 are `Accepted` wrapped (48 as written without the second attempt, 86 with it: its 38 terms are all
  here), 32 stop at `OwnName` (10 of them at `ShortRec` as written, in both arms), 6 at `CmpValue` and 3 at `ShortRec`. So with the
  call as the source the second attempt takes nothing in this family; the templates it took (b2) were not run. As in
  e2 this is the gate's verdict on a wrapper in the source, not an install; none is `Rejected` and none panics.

Left open: a step budget that literal-dense terms outgrow, a duplication policy for the distribute step (kept parked
by decision j1, with a sharper trigger), and the cost of the curry's identity (`PARKED.md`, three entries); one census term is still `NotCovered` at the production cap (a tower of `add`s on
a parameter, `Accepted` at 2^23; `PARKED.md`, "A gate budget of 2^25"). The census is mostly fuzz terms, dense in literals, so
the share on other programs is not known.
