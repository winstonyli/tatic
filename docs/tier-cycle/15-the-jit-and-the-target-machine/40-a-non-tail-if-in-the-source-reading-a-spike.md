### A non-tail If in the source reading: a spike (2026-11-16)

`proof/gate.rs#parse` read an `If` only in tail position, so `calls_a_capturing_closure_picked_by_if` (row A), whose
`if` picks the closure a combinator is called with, was `NotCovered`. Everything below the gate already took an `If`
in any position: `Source::cps` copies the continuation into both arms, and the machine's meaning copies the rest of
its code into both arms the same way (`machine/prog.rs`, `Ins::If` in `seq_step`), so the walk pairs them arm by arm.
The spikes below weighed how to read one, and what it costs. The decision (g1) was the cheapest: delete the guard and
the `tail` flag (J0), landed with spec `docs/superpowers/specs/2026-11-16-non-tail-if-in-the-source-reading-design.md`.
`VERDICTS` then reads 35 / 5 / 0. Work is `tatic_kernel::work()`, build plus check, as untimed counts; the cap
`MAX_GATE_WORK` is 2^21. Landed, row A costs 45,445 to build and 16,953 to check. Its mutants are `Rejected`
(`proof/tests/gate_mutants.rs#the_capturing_if_rows_mutants_are_rejected`): the arms swapped, `lt` to `le` and a
constant stored in place of `x` at the walk, and the call after the `If` dropped or aimed at the entry at the pairing
check, since either leaves the entry calling nothing where the source calls `$c0`.

**J0: the guard deleted.** Patch `docs/superpowers/spikes/2026-11-16-s1-non-tail-if-spike-j0.patch` (on `01874f1`),
run `2026-11-16-s1-sweep-j0b`.

| term | J0 total | fraction of the cap |
|---|---|---|
| row A as the census gates it (specialised) | 62,398 | 0.030 |
| k `If`s summed as operands, k = 9 | 955,319 | 0.456 |
| the same, k = 10 | 1,900,943 | 0.906 |
| the same, k = 11 | 3,791,719 | 1.81 (`NotCovered`, over the work budget) |
| k `If`s as call arguments, k = 10 | 1,778,650 | 0.848 |
| k `If`s nested in an arm, k = 10 | 43,268 | 0.021 |

Sequential `If`s double the work, since each copies everything after it; nested ones stay linear, since an arm's rest
is its parent's continuation. With the guard gone, `\a b. if (if a < b then a else b) < 1 then 1 else 0` (an `If`
inside a condition's comparison) is `Accepted` too (run `2026-11-16-s1-cond-probe`), and the suite fails only the
pins of the old refusal (run `2026-11-16-s1-j0-suite-nff`).

**J: lifting `k` once in `cps`.** J0 plus `cps`'s `If` arm binding the continuation once with `SEnv::kont` (patch
`docs/superpowers/spikes/2026-11-16-s1-non-tail-if-spike-j.patch`). The summed shape at k = 10 and 11 cost 1,768,515 and
3,540,801, so the doubling
stays, and both work goldens move (runs `2026-11-16-s1-sweep-j`, `-j-suite`).

**How many sequential non-tail Ifs the repo has.** A count over every term the tests compile (patch
`docs/superpowers/spikes/2026-11-16-s1-if-corpus-probe.patch`; its output only the scratch report kept, so the figures
are here): 5079 compiled terms, 151 IR-fuzz terms and 1900 gate calls. Per function, the number of sequential non-tail
`If`s was 0 in 2301, 1 in 1805, 2 in 660, 3 in 203, 4 in 78, 5 in 15, 6 in 13, 7 in 4, and 8 or more in none.
Hand-written terms have at most 1. The generated terms whose copies multiply to the largest totals (384 to 432, about
k = 8.6) are `NotCovered` for other reasons, so their `If` cost is unmeasured. An early refusal in `parse` past some k
was weighed and not taken; a corpus guard on the parked trigger is open.
The suite runs with the probe applied hold only the suites' results, not the figures: `2026-11-16-s1d-corpus-suite3-2`
passed, and with J0, `-j0-suite2` failed only the four pins of the old refusal.

**A walk memo.** Memoising the walk and the build on a repeated continuation (patch
`docs/superpowers/spikes/2026-11-16-s1-walk-memo-spike-a4a5.patch`) brings the summed shape to about k². It works by
recognising the copied shape, and falls back to the full walk without a word when the shape is not recognised, so a
small change elsewhere could bring the doubling back unseen. Not taken (runs `2026-11-16-wm-*`).

**a3: a real join.** A `Join` constructor on both sides and a `MeaningEnv.jn` field for it (patch
`docs/superpowers/spikes/2026-11-16-s1-join-spike-a3.patch`). No cliff up to k = 32, but the check's work grows about
×3.5 per doubling of k (cause not found in this spike), and the trusted `seq_step` and `cps` keep a `tail` branch that
copies (runs `2026-11-16-a3-sweep4`, `-final`).

**a3k: a join only past a non-atomic continuation.** a3 lifting the join only when the continuation is not atomic
(patch `docs/superpowers/spikes/2026-11-16-s1-join-spike-a3k.patch`). There is no `tail` flag, but `seq_step` tests
whether the rest is empty and `cps` tests the probe's shape, and the two must agree; about 60 net trusted lines. The
quadratic check was the applied proof's inferred type carrying the remaining chain, so the kernel's `instantiate_n`
dominated; a typed apply in the walk makes the summed and argument shapes about ×2 per doubling up to k = 64. Nested
`If`s then become about ×3 to ×3.5 per doubling, because the join relation is proved once per path (2080 walks at
k = 64), where J0 keeps them linear. The 2080 walks and the typed apply are run `2026-11-16-a3k-typed3`;
the sweep and all 6 of its mutants `Rejected`, run `2026-11-16-a3k-final1` (its suite, `-suite1`, fails only the
old refusal's pins and the two goldens).

**k1b: a proved `ReturnCall`.** Decision n1 kept tail calls out of the meaning (k2: the printer's tail rule fails
safe). The spike gives `Ins::ReturnCall` the meaning `calls idx fr2 mu ret`, `ret` the activation's continuation
(patch `docs/superpowers/spikes/2026-11-16-s1-return-call-spike-k1b.patch`). The walk is unchanged, every census row
stays `Accepted`, a non-tail `ReturnCall` is `Rejected` at the Walk layer on 3 of 3 terms, and the printer's tail rule
is deleted (runs `2026-11-16-k1b-mutants`, `-lib2`; in `-lib2` the census golden moves by at most 4.3%, on
`a_pap_non_capturing`). Its open points are in `PARKED.md`, "A proved tail call".

Parked: "A join continuation at a non-tail `If`" (`PARKED.md`), with the trigger the corpus count sets.
