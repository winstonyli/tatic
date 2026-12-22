### The applied entry (2026-12-21)

The question: the design of `docs/superpowers/specs/2026-12-21-applied-entry-design.md` compiles a term for a call
of `n` arguments from the term itself or from the call closed over its arguments, the applied term. Which terms
should take which source, and what does a recursive function's own name as a value
(`docs/superpowers/specs/2026-12-19-self-ref-design.md`) cost and take once the applied term exists? Nothing here
is built: every number is from a probe in the test harness, reverted after its run. The measurements before these
are in "The fold step (2026-12-11)" (e2, g3, i3).

- **One source or two: where the count is the term's own, the applied term changes no module of a lambda chain and
  every module of a compiled root `Rec`**
  (j survey, 2026-12-21; run `2026-12-21-j-probes`, `docs/runs/2026-12-21/scripts/j_ed.py`, `j_prep.py`, `j_run.sh`
  and `j_tab.py`, rows in `docs/runs/2026-12-21/j2_modules.tsv`). The applied term is built in the store, as the
  constructor would build it; it equals the parsed wrapper for all 1918 terms of the typed family. A term's own
  count is what the reading takes (`shape.rs#peel`: the leading lambdas, or a root `Rec`'s binders); it is the
  least typed count for 1481 terms (1302 lambda chains, 179 root `Rec`s) and differs for 437. Of the 1302 chains
  1189 compile, as written and applied, to the same WAT with the same gate work; for 335 of them the applied
  source adds a checked trace where there was none. Of the 179 root `Rec`s 154 compile both ways and none to the
  same module: the `Rec` becomes a nested one, with bytes 1.15 times at the median (1.02 to 1.32) and gate work
  1.37 times (1.01 to 4.30), every verdict unchanged. Where the counts differ, 50 terms compile as written and 397
  applied, all `Accepted`.
- **No corpus term is declined by the applied term's size** (same run, `docs/runs/2026-12-21/j1_sizes.tsv`: the
  family, the 41 census builders, the 1806 terms of `docs/runs/2026-12-11/census-fr.tsv` and the 4391 templates).
  The applied term adds 3n nodes to the tree. Two census rows (one fixture in both corpora, by name and size) have more than 4096 distinct nodes and
  are `Accepted` at the same gate work from either source; one term, a tree of exactly 16384, is 16387 applied, three
  over the compiler's limit, compiles from its specialised form and is `NotCovered` at the gate's budget as it is
  written (`docs/runs/2026-12-21/j1_big.txt`). No root `Rec` of a corpus sits within three nodes of the compiler's limit, where the wrapper alone
  would decline it (an inference from the sizes, not a run). The fuzzers' terms and the hand-built unit tests were
  not sized.
- **The 86 recorded b2 templates do not need the second attempt once applied** (same run,
  `docs/runs/2026-12-21/j3_b2.tsv`): 82 are typed and `Accepted` at their least typed count with the second
  attempt and without it, the 30 that z1 took among them; 4 are not typed at any count.
- **Instructions of the compile stage: two sources 0.92 of today's, one source 1.06** (run `2026-12-21-j-counts`,
  `docs/runs/2026-12-21/scripts/j_count.sh` and `j_tab4.py`, counts in `docs/runs/2026-12-21/j4_counts.tsv`).
  `compile_specialised_why` alone over the family's 1918 terms, with no gate and no install, best of two batches of
  3 on CPU 4: today 11,151,769,255 (1393 compile); the applied term where the own count differs 10,388,548,768
  (1740 compile); the applied term always 11,682,394,309 (1740); the second arm with the second attempt removed
  10,349,931,016. Those are whole-process counts (ratios 0.93 and 1.05); generating and parsing the terms is 1.66 to 1.68 G of
  each, and the ratios in the title are net of it. Batches of a compile arm differ by at most 0.4%; the parse-only
  arm's two batches differed by 3.1% on one exe.
  The gate's work on the 347 more terms that compile is not in these counts, and the split of the one-source arm's
  extra between chains and root `Rec`s was not measured. A count, not a time.
- **With the own-name spike the family's `Accepted` go from 1737 to 1814, by a retry, by a syntactic test or by
  wrapping every term alike** (k survey, 2026-12-21; run `2026-12-21-k-survey-k1`, in a worktree with
  `docs/superpowers/spikes/2026-12-21-k1-self-ref-on-main.patch` applied; `docs/runs/2026-12-21/scripts/k_ed.py`,
  `k_run.sh`, `k_tab.py` and `k_tab2.py`, rows in `docs/runs/2026-12-21/k1_arms.tsv`). Two arms were run, each
  term as written (1440 `Accepted`) and applied at its least typed count (1814); the others are composed from
  them. The applied term only where the least typed count differs from the binders written: 1804, with 23 root `Rec`s left at `OwnName`. Those 23 tried
  applied as well: 1814 (10 more `Accepted`, 8 a call cycle, 4 `Width`, 1 `CmpValue`), which differs from the
  all-applied arm on one term's cause. What is left of the all-applied arm's 104: 47 `NotCovered` at a call cycle
  and 3 at the work budget, 27 `CmpValue`, 21 `Width`, 6 `ShortRec`. No term `Accepted` on main is lost in any arm.
  The second attempt was in place in these arms. A test over the source, "the root `Rec`'s name occurs other than
  as the head of a call of all its binders, or under an inner binder, a `let` body included", marks all 26 root
  `Rec`s the spike declines at their name and 5 others, 4 `Accepted` either way and 1 `ShortRec` as written and a call cycle applied (1814
  again); it was fitted on this family, its first form missing one term, and has no held-out check.
- **Recursion through the name runs out of Wasm stack between 8000 and 10000 deep, a quarter of an exact self
  call's depth, and the engine then answers a trap where the interpreter answers** (runs `2026-12-21-k-survey-k3depth`
  and `2026-12-21-k-survey-k3bisect`, `docs/runs/2026-12-21/scripts/k3_run.sh`, lines in
  `docs/runs/2026-12-21/k3_depth.txt`; the terms are `docs/runs/2026-12-21/k3_terms.txt`, their compile rows
  `docs/runs/2026-12-21/k3_compile.tsv`, all on the spike's tree). Three hand-written terms whose `Rec` answers a closure that calls the name
  are `Accepted` with a self reference and install. Each answers at depth 8000 and traps (`StackOverflow`) at
  10000, in tail position too: a call through the name is a table call, never the loop. An exact self call not in
  tail position answers at 30000 and traps at 40000; one in tail position answers at 10^6. `eval`, on the probe's
  256 MB thread, answers all three at 10^5 and the one bisected at 600000, where it dies at 800000. An installed term's trap is returned as its answer
  (`jit.rs#invoke`); the samples are at most 12 deep, so the install cannot see it. How many of the family's
  `Accepted` terms hold a self reference was not counted, and the heap growth the design warns of was not tested.
  Of the other shapes tried (the name let-bound, chosen by an `if`, or passed to a function that calls it back)
  none compiles with a self reference: each is contracted away by the specialiser or is a call cycle.
