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

**Where the terms come from.** All 103, and 253 of the 312 over 2^21, are from one fuzz,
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
  `wb_q3c_shape.py`). So each piece costs more in a larger module. Why is inferred, not measured:
  `statement.rs#Ctxt::real` lifts the pieces a piece embeds, and that lifting grows with the module. A counter of
  shift work per piece against its callee subtree would confirm it (one rebuild and one split run).

**Unsharing is a small part on the terms main accepts.** The 1058 replayed through main's gate (run
`2026-12-04-wb-main-replay`; its exe was main's b9d8b53 built in a worktree since deleted, and the row records the
spike's commit) against the spike (`wb_q4_unshare.py`): total work 141.8 M against 145.6 M, 1.027 times; per term the
ratio's median is 1.018, p90 1.147, at most 1.64. Terms whose position count is unchanged (473) still cost 1.05 times,
those at `pu / ps` 1.3 to 2 cost 1.18. **Not shown:** what unsharing costs the over-budget terms, whose `pu / ps` is
2.3 and which cannot run shared at all (their shared module is cyclic); the 1058 hold only 3 terms past a ratio of 2.

Candidates, none built, parked in `PARKED.md`, "Proof shapes and compiled evaluation": "One piece memo across
`proof_open` calls", "A piece's cost that grows with its module", "A proof per distinct lambda", "A gate budget of
2^25" and "A work estimate from the position count".
