### The held-out laws under an SMT solver (2026-11-19)
The loops prove at width 4 only (`docs/tier-cycle/`, "The frontier and v0.5"). An off-the-shelf bit-vector solver found
no counterexample to any of the band-15 held-out laws at any width from 4 to 64. That is evidence that the width-4 laws
in this band are uniform in the width, not a proof that they are. Of 4985 (law, width) pairs, Bitwuzla proved 4960
(`unsat`), refuted none, and left 25 undecided at widths 16 to 64 under a 10 s limit. This was a solver-only baseline:
it does not test which rewrites the gate applies or what the kernel proves. It bears on PARKED "Search alongside
execution, and laws uniform in the width (goal D)".

- **Inputs.** `crates/church-bv/data/held_15.txt` has 1000 laws over x, y and z. The repo's screen (`Term::is_law`,
  k = 3: the corners and 202 pseudo-random inputs at every width 1 to 6) passes 997. The 3 rejects (laws 432, 530
  and 555, counting from 0 after the header) are refuted only at width 1, on x = y = z = 0, and each holds on all 4096
  inputs at width 4. They use `shr1(-1, 0)` or `sub(0, -1)`, which are 0 and 1 at width 1. So "fails the screen" means
  "false at width 1" here, not "false".
- **The converter is checked against the repo.** A throwaway ignored test (`smt_baseline_dump`, run
  `2026-11-19-smt-repo-eval`, never committed) dumped the repo's evaluator (`Term::interp`) for every law. On the
  first 10 screened laws x 64 inputs at width 4, Bitwuzla's values of both sides agree with the repo's on 640 of 640.
  A mutated converter (sub as `bvadd`, `shr1` as `bvshl`) flags 5 of the 10 laws, so the check can fail. Over all 997
  laws at width 4, the repo's exhaustive check and Bitwuzla agree: every law holds and is `unsat`.

| width | unsat | sat | undecided | median ms | max ms |
|---|---|---|---|---|---|
| 4 | 997 | 0 | 0 | 90.8 | 1486.7 |
| 8 | 997 | 0 | 0 | 91.9 | 5550.9 |
| 16 | 996 | 0 | 1 | 91.9 | 10272.3 |
| 32 | 991 | 0 | 6 | 103.2 | 10246.3 |
| 64 | 979 | 0 | 18 | 110.2 | 10612.0 |

Counts are final: the 58 first-run timeouts were rerun one at a time (`2026-11-19-smt-baseline-rerun`, 62% CPU at the
start), and 33 of them came back `unsat` in 0.9 to 9.4 s. The 25 still undecided are spread over 18 laws (law 307 at
widths 16, 32 and 64; laws 172, 254, 300, 339 and 805 at 32 and 64; the rest at 64 only). Times come from the
8-job run (`2026-11-19-smt-baseline-full`, 99% CPU at the start, from other sessions plus this one). They include
process start-up and are contended, so they are only indicative. Under load, Bitwuzla's limit overshoots in wall
time: some reruns took 15 to 19 s against the 10 s limit before reporting `unknown`.

Solver: Bitwuzla 0.10.0, the static Win64 zip from its GitHub release (sha256 a3df016f…62e84443, matching GitHub's
asset digest). It was not installed and is not committed. Each (law, width) pair ran as its own process. The
scripts are in `docs/runs/2026-11-19/scripts/smt-baseline/`; they ran from an untracked `scratch/smt-baseline/` with
the solver, the 4985 generated queries and the data beside them, so their relative paths assume that layout. The
results, the rerun, the repo's dump and the tables are in `docs/runs/2026-11-19/smt-baseline/`.
