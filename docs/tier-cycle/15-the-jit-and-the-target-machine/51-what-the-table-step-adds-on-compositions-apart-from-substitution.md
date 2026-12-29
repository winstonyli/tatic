### What the table step adds on compositions, apart from substitution (2026-12-28)

"The table step on compositions of the routines (2026-12-28)" counted 368 of 1,075 compositions smaller with the inner
routine's body substituted, under laws mined from those same compositions, and left three things open: how much of the
fall is substitution with no law, whether the laws fire on compositions they were not mined from, and what substituting
an operator argument would change in the engine. A read of the code and a second probe in tests, reverted
(`docs/runs/2026-12-28/patches/v18_separating_probe.patch`); every row is in `docs/runs/2026-12-28/v18_separating.tsv`
(run `2026-12-28-l1-separating`, 2,192 s; the class table of 341,912 classes was built in 1.8 s of it), summarised by
`docs/runs/2026-12-28/scripts/v18_separating_summary.py`.

**Substituting an operator argument is a change to the checker, not only to the policy.** The specialiser's trace is
replayed by `crates/tatic/src/verify/spec_check.rs#beta_v`, which refuses a redex whose argument is not a value
("redex argument is not a value"; a value is a variable, a literal, a lambda or a `rec`, `#is_value`), and a table step
refuses a law argument the same way ("a table argument is not a value"). So a spine policy that substituted an operator
term would produce a trace the checker rejects. It refuses every non-value argument, a total operator included; the
reason is not written there, and is read here as evaluation order (an inference): `div` and `mod` have no value on a zero
divisor, and `div` none on the least integer by -1 (`PrimOp::value`); every other operator is total, the shifts
included. The 25 routines use neither `div` nor `mod`, so nothing measured here bears on an operator that can fail.
`crates/tatic/src/jit/specialise.rs#occurrences` counts a use in one arm of an `if` as a single use, so "used once"
does not mean "evaluated on every path": sinking the argument to its use keeps answers only where the argument cannot
fail. This probe and the earlier one wrote the substituted form as source text of its own; neither proved it equal to
the `let` form.

**What substitution gives with no law, and what the laws add.** Module instructions of the 1,075 compositions, in the
form the engine keeps (a `let`) and with the argument substituted at every use, under no law, the 13 laws of the
routines alone, and the laws mined on the form's own compositions (31 and 738):

| form | laws | parameter used once (275) | twice or more (800) | all |
|---|---|---|---|---|
| `let` | none | 4,247 | 13,614 | 17,861 |
| `let` | the routines' 13 | 3,177 | 10,464 | 13,641 |
| `let` | its own 31 | 3,169 | 10,416 | 13,585 |
| substituted | none | 3,347 | 16,482 | 19,829 |
| substituted | the routines' 13 | 2,833 | 13,492 | 16,325 |
| substituted | its own 738 | 2,055 | 9,498 | 11,553 |

- Used once: substitution alone takes 21% off (4,247 to 3,347), and with no law it is smaller on all 275. Under the
  routines' laws it takes 11% off in total (3,177 to 2,833), smaller on 145 and larger on 95; under each form's own
  laws, smaller on 246 and larger on 14 (the 14 of the earlier section, which are larger under the routines' laws too).
- Used twice or more: with no law, or the routines' laws, the substituted form is the larger one in total (larger on
  734 of the 800 with no law and 598 under the routines' laws). In total it is smaller only under the 738 laws mined on
  the compositions themselves.
- The fall the earlier section reports, 13,585 to 11,553, is therefore the 738 laws: with the routines' laws alone the
  substituted form is 20% larger than the `let` form over all compositions (16,325 against 13,641).

**Most of the 738 laws fire on at most one composition.** A table step names its law, so the trace counts firings: 1,536 table
steps on the substituted compositions. Of the 738 laws 129 fire on no composition (why is not measured: a law may fire only in a routine, which the count
leaves out, or another law may take its instance first), 432 on exactly one, 123 on two to four, 43 on five to nineteen and 11 on
twenty or more (55 at most). The ten laws that fire most take 30% of the firings and the fifty 51%. In the `let` form
the 31 laws take 1,022 steps, 91% of them by ten laws.

**Laws mined on other compositions keep 4% to 27% of the fall.** The substituted compositions measured under laws
mined from the 25 routines and the other half of the compositions, both halves in turn, three ways of halving: by
composition index, by inner routine, and by both routines (laws mined from the routines and from compositions of one
half of them, measured on compositions of the other half, 539 in all):

| held out by | laws mined (two halves) | compositions | instructions, routines' laws | held-out laws | all 738 | share of the fall kept | smaller than under the routines' laws: held-out, all |
|---|---|---|---|---|---|---|---|
| composition index | 464, 433 | 1,075 | 16,325 | 15,033 | 11,553 | 27.1% | 257, 620 |
| inner routine | 445, 390 | 1,075 | 16,325 | 15,617 | 11,553 | 14.8% | 126, 620 |
| both routines | 326, 196 | 539 | 8,225 | 8,127 | 5,789 | 4.0% | 26, 313 |

Every half is mined with all 25 routines; only compositions are held out. On pairs of routines none of whose
compositions the laws were mined from, 26 of 539 get smaller. The halves by index share `f`, the parameter and `g` with
their training half, the weakest of the three. The third way mines from a quarter of the compositions (196 and 326 laws
against 738), so the size of the training set and the distance of the held-out compositions are not separated.

**Why a law is close to a term.** A law's variable matches a variable or a literal, never a compound term
(`crates/tatic/src/jit/specialise.rs#instance`), so each shape of operator tree needs a law of its own. Counted on the
earlier probe's offers (`docs/runs/2026-12-28/scripts/v18_law_subsumption.py`): if a variable could bind a compound
term, 401 of the 738 accepted laws would have a left side that another accepted law rewrites (332 at the root), which
leaves at most 337. That is a count of matches in the text, not a rewrite system built and run.

**A `let` as a local, read not built.** A `let` of an operator term compiles to a second function and a call
(`crates/tatic/src/jit/shape.rs#classify` gives `Shape::CombinatorCall`); a frame slot would keep evaluation order and
copy nothing. The emitter already sets scratch slots and the machine model gives them a meaning, but the gate's reading
of the source has no binder (`Src` in tatic-wasm's `machine/source.rs`), and every place that numbers lambda positions
or resolves a variable would need a `let` depth. Not built and not sized by a test. The cheapest check: one simulator
case with a pure operator set to a scratch slot and read twice, against the source with the argument written twice.

**What this does and does not show.**
- With the laws the engine could know ahead of time (the routines' 13), substituting pays where the parameter is used
  once (11% in total) and costs where it is used more often. On these 25 routines the step's work across a seam comes
  from laws mined on the compositions measured; laws mined on other compositions keep 4% to 27% of it. A larger corpus
  mined ahead of time was not tried.
- Mining on the code being installed would put the proposer, the prover and the class table in the engine, at a law
  gate cost of 20,378 kernel work a law at the median (the earlier section), before the prover's own work.
- Nothing was built: the checker, the specialiser and the compiler are as they were. Counts are trees and wasm
  instructions; no time or machine code was measured. Ship or delete is not decided.
