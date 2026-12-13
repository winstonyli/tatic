### What gate work is made of once lambdas are unshared (g4, 2026-12-04)

The question: with one position per lambda occurrence and per-site callee classes
(`docs/superpowers/specs/2026-12-03-callee-certificate-design.md`, stage 0), 311 of the 746 terms the call cycle
declined are over the gate's work cap of 2^21 and 103 over 2^23. What makes them cost that, and is it the unsharing?

Setup: the stage-0 spike (`docs/superpowers/spikes/2026-12-03-f-reach-spike.patch` on b9d8b53) with temporary phase
counters (`docs/superpowers/spikes/2026-12-04-f-reach-triage-and-split.patch` on top of it, env `TATIC_WORK_SPLIT`),
replayed over the census `2026-12-03-gatecov-census-fr` (1806 distinct terms: 1058 `Accepted` on main, 746 call cycle,
2 over budget). `pu` is a term's position count unshared, `ps` shared. Scripts: `docs/runs/2026-12-03/scripts/wb_*.py`
(`wb_join.py` loads the runs). The machine was 80-100% busy with other sessions throughout, so times are upper bounds;
work counts repeat to within 0.45% between runs of one term (they depend on the thread's kernel memo).

**Work follows the position count, and is quadratic in it.** Over the completed terms with `pu` under 160 (1348 terms;
`wb_q1b_range.py`): work = 25,985 + 19,660 pu + 256.2 pu^2, R2 0.995, relative residual 0.17. A power law fitted under
2^21 (exponent 0.96) under-predicts the terms that finish between 2^21 and 2^23 by 1.7 times; the local exponent rises
from 1.0 at `pu` 8-20 to 1.47 at 100-160. Term size, depth, site count and class size add nothing (the largest class
is 2 on every cycle term, the passes at most 3).

**The quadratic holds beyond its range.** 12 of the 103 terms over 2^23, sampled by `pu` (seed 20261203,
`wb_sample.py`), replayed at 2^25 (run `2026-12-03-wb-over25`): all 12 `Accepted`, work 8.5 M to 24.3 M, each within
0.95 to 1.07 of the fit's prediction though 9 of them lie past `pu` 160; the slowest took 250 s. The fit predicts 7.9 M
to 25.5 M for all 103, so 2^25 should hold them (inferred: 91 were not run).

**Where the terms come from.** All 103, and 253 of the 312 over 2^21 (the 311 call-cycle terms above and one of the
census's two over-budget terms, the gate's own over-budget test, which stays over; all 253 are among the 311;
recounted 2026-12-10 from the same runs), are from one fuzz,
`over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs`: an over-2^23 term has a median of 14
blocks (an `if` with two lambda arms) nested 3 deep, `pu` 176 (at most 279), and `pu / ps` 2.3 against 1.2 for the
completed terms (`wb_q1c_blocks.py`).

**Where the work goes** (run `2026-12-03-wb-split2`, the 34 terms with `pu` of 40 or more, 228.5 M work;
`wb_q3_split.py`, `wb_q3b_growth.py`):

| Phase | Share | Quadratic coefficient (per pu^2) |
|---|---|---|
| `whnf` of machine and source per position, in the simulation | 59.8% | 165 |
| rebuilding statement pieces inside each `proof_open` | 26.2% | 85.9 |
| the kernel's check (`holds`) | 6.9% | 9.4 |
| the statement build | 5.0% | 12.9 |
| the rest | 2.1% | |

- The statement builds one piece per position; the proof rebuilds 5.7 (4.5 on small terms, 6.5 past `pu` 160),
  because each `sim.rs#proof_open` starts a fresh `statement.rs#Ctxt` and rebuilds its callees' pieces.
- The quadratic term is not more pieces: the statement build makes exactly one per position and is still quadratic
  (R2 0.999). Work per position rises from 28.6 k (`pu` under 10) to 67 k (160-300) while the module's shape stays
  flat (about 10 instructions and one call edge per record, frames 4 to 6 wide; run `2026-12-04-wb-shape2`,
  `wb_q3c_shape.py`). So each piece costs more in a larger module.

**What the growth is, as far as counters reach** (n2, 2026-12-04; counters by kernel worker and sub-phase,
`docs/superpowers/spikes/2026-12-04-f-reach-work-kinds.patch` on the two patches above; run `2026-12-04-wc-split2b`,
the same 50 terms, whose per-position rows sum to each term's work exactly; scripts
`docs/runs/2026-12-04/scripts/wc_*.py`, the `wc_v_*.py` ones the independent recount):

- The piece builds (statement plus the rebuilds in the proof, 36% of the quadratic coefficient) are all shift and
  instantiate work under `encoding/cx.rs#Cx::at` (about 60%) and `Cx::lift` (about 40%). A one-instruction leaf
  lambda of one hash costs 12 work more to build per position of the module it sits in (102 such lambdas, 3517
  occurrences), so the cost follows the module, not the lambda.
- **Refuted:** that a lift renames more binders in a larger module. The binders a lift uses stay at 7 to 8 from
  the smallest modules to the largest. The lifted term's loose-variable count does grow (it is the `proof_open`
  context depth, about 10 to 21), but it is a proxy, not the cause: with the handler below pruned it is unchanged and
  the lift cost is flat.

**The cause: every piece carries a `call_indirect` handler over the whole module** (o3, 2026-12-04;
`docs/superpowers/spikes/2026-12-04-f-reach-handler-and-quotient.patch`, scripts `docs/runs/2026-12-04/scripts/wd_*.py`).
`machine/prog.rs#interp` builds the machine's `call_indirect` arm in each piece with one test per member of every
dynamic set, so a handler has about as many members as the module has positions (7.15 work a member to build). Every
machine term that embeds it is shifted, lifted and reduced at that size: 99.3% of the simulation's quadratic
coefficient is `whnf` at the machine's branch steps, whose count per position is flat while the work of one grows 49
per module position for the same lambda (69 classes of equal lambdas in modules of different size).

The intervention, on the same 50 terms (run `2026-12-04-wd-split2-ci` against `2026-12-04-wd-split2`, env
`TATIC_WD_CI`): a piece's handler built over the sets its own code's `call_indirect`s name, and nothing else.
Every verdict is unchanged, total work falls to 0.388 times (231.2 M to 89.7 M) and the quadratic coefficient from
275 to 11.4 (96% gone; the simulation's from 165 to 5, the rebuilds' from 86 to 5.5); 32 of the 50 then fit in 2^21.
**On the over-budget terms** (q2, 2026-12-04; `docs/superpowers/spikes/2026-12-04-f-reach-p1-break-cases.patch`, scripts
`docs/runs/2026-12-04/scripts/wf_*.py`): all 103 terms over 2^23 stay `Accepted` and their work falls to 0.334 times
(1334.5 M to 446.0 M, run `2026-12-04-wf-over103-ci`); all 103 then fit in 2^23 and 56 in 2^22, none in 2^21. The
1058 keep their verdicts at 0.86 times the work (run `2026-12-04-wf-main-ci`). Pooled over 1173 terms the fit's
quadratic coefficient goes from 254 to 11.8. With one position per lambda and class as well (below) the 103 are at
0.29 times (run `2026-12-04-wf-over103-ciq`): the two savings compose, less than multiplicatively. No test of the
spike's mutant suites changes verdict or layer with the pruned handler, nor any of 257 constructed cases (operands
and call targets retargeted in callers and callees of 10 fixtures). The argument that the pruned and the full
handler agree is the callee spec's D1a (`docs/superpowers/specs/2026-12-03-callee-certificate-design.md`), and the
handler is built that way since stage 2. **Not shown:** how the kernel's `whnf` comes to pay per member at a branch;
a residue still grows after pruning (1706 to 3316 work a branch step across the size bands).

**Unsharing is a small part on the terms main accepts.** The 1058 replayed through main's gate (run
`2026-12-04-wb-main-replay`; its exe was main's b9d8b53 built in a worktree since deleted, and the row records the
spike's commit) against the spike (`wb_q4_unshare.py`): total work 141.8 M against 145.6 M, 1.027 times; per term the
ratio's median is 1.018, p90 1.147, at most 1.64. Terms whose position count is unchanged (473) still cost 1.05 times,
those at `pu / ps` 1.3 to 2 cost 1.18.

**What unsharing costs the over-budget terms is bounded, not measured** (n3, 2026-12-04; they cannot run shared,
their shared module being cyclic). On the 12 sampled terms over 2^23 (run `2026-12-04-wc-over12`), 1267 of 2257
positions repeat an earlier position's lambda, 1127 of them (89%) with the same callees at every site, and those
repeats carry 27.8% of the work (30.3% with their statement pieces; 21.4% on 12 terms between 2^21 and 2^23, run
`2026-12-04-wc-mid12`). That share is neither a floor nor a ceiling on what proving a lambda once would save: on
the 1058, where the shared cost is known (run `2026-12-04-wc-main1058` against `2026-12-04-wb-main-replay`), it
predicts 5.48 M saved where 3.75 M is, over-predicting in every band of repeat share but the last (3 terms); and
16 of the 27.8 points are piece rebuilds that would move to the first occurrence. Firmly the repeats' own: 14
points. **Refuted:** scaling the quadratic fit down to distinct lambdas (it puts the 12 at 26% of their work):
the same scaling predicts a ratio of 0.78 on the 1058 where 0.98 is measured.

**One position per lambda and class, measured** (o4, 2026-12-04; same patch, env `TATIC_QUOTIENT`, both arms from one
exe; `wd_q_analyze.py`). Occurrences of one lambda with the same callees at every site, recursively, and the same
occurrence sequence share a position (a partition refinement of the unshared module; its call graph stays acyclic on
every term). Positions fall to 0.56 times on the 12 sampled terms and work to 0.755 (157.1 M to 118.7 M, runs
`2026-12-04-we-over12-u2`, `-q3`), under the 27.8% the repeats carried; on all 103 terms over 2^23 work falls to
0.78 (runs `2026-12-04-we-over103-u`, `-q`): 40 fit in 2^23 and 98 in 2^24, none in 2^22. On the 1058 it is 0.966 of
the unshared work and 0.991 of main's shared work. Every `Accepted` term stays `Accepted` (1185 terms, none gained).
**What it rests on:** the classes are the unshared reading's, carried through the merge. The gate's own reading run on
the merged module gives larger classes and a cyclic call graph on all 127 over-budget terms, since a merged position
joins the slots of every context it stands for; so this needs a reading that keeps contexts apart, or the unshared
reading plus a checked merge. No mutant was run against the merged module.

Candidates, none built, parked in `PARKED.md`, "Proof shapes and compiled evaluation": "A `call_indirect` handler
over a piece's own tables", "One position per lambda and class", "A gate
budget of 2^25" and "A work estimate from the position count". (The piece memo this list once held was built as one head scope, 2026-12-12: "The fold step (2026-12-11)".)
