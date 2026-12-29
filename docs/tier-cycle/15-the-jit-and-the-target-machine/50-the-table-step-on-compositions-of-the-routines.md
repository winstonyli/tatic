### The table step on compositions of the routines (2026-12-28)

The question (milestone v0.18 of `ROADMAP.md`): does an accepted law fire across the seam of two routines, on code
that was not written as an identity? The step and what it does on the routines alone are in "The class table step
(2026-12-27)", whose parked entry waits on this count (`PARKED.md`, "A shared laws crate, and the table step outside
tests"). A probe in tests, reverted (`docs/runs/2026-12-28/patches/v18_compositions_probe.patch`); every row is in
`docs/runs/2026-12-28/v18_compositions.tsv` (run `2026-12-28-h1-compositions-5`, 532 s for both forms).

**The workload.** The 25 routines of `docs/corpora/hd-own/cases.txt` have 43 parameters between them. A composition is
a routine `f` with the result of a routine `g` at one of its parameters and `x y z` elsewhere, `g` over the first of
`x y z`: 43 times 25, 1,075 terms. Each is measured against its own parts: the two routines each specialised under the
laws and then composed (the step applied to `f` and to `g` alone) against the composition specialised under the laws
(the step applied to the whole). The laws are the proposer's (`crates/tatic/src/testing/law_proposer.rs` (deleted in v0.18)), run on the
25 routines and the 1,075 compositions together, each proved by church-bv and accepted by the law gate.

**As the engine specialises today: 13 of 1,075.** The composition is written as an application, `(f (g x y) y)`. The
specialiser substitutes an argument only when it is a variable, a literal, or a lambda or `rec` that is closed or
whose parameter is used at most once and not under an unapplied lambda
(`crates/tatic/src/jit/specialise.rs#reducible`), so an operator term stays bound by a `let`, and the table step
rewrote nothing across one (read from the rows, not from a test of its own). The whole is smaller than the parts on 13
compositions, all with `g` the one routine whose representative is a bare variable (`xor(xor(x, y), y)`, which is
`x`), so that `f` is left with the same variable twice (`(and v0 v0)`, `(sub v0 v0)`). The compositions add 22 offers
and 18 laws to the routines' 13 (31 laws of 35 offers; the four refused are those church-bv gives no proof for). The
trees fall from 19,842 nodes to 19,786, 0.3%, and the modules from 13,641 instructions to 13,585, 0.4%. Under the
routines' 13 laws alone no composition is smaller than its parts (the parts are the ones rewritten under all the laws,
so this count and the 5 below are lower bounds).

**With `g`'s body written in place of the parameter: 368 of 1,075.** The same compositions with the argument
substituted at every use, which is what the specialiser would produce if it inlined an operator term:

| | compositions | tree, parts | tree, whole | module instructions, parts | whole |
|---|---|---|---|---|---|
| all | 1,075 | 15,954 | 14,778 | 12,729 | 11,553 |

The whole is smaller than the parts on 368, the same on 627 and larger on 80 (an inference, not tested: the step takes the first law that
matches, and a rewrite of the whole can leave a larger term than the rewrites of the parts did). Trees fall 7.4% and instructions 9.2%. It takes 738
laws of 838 offers (94 with no proof from church-bv, 6 over the law cap of `1 << 17`); the accepted ones cost 3,210 to
81,837 kernel work each, 20,378 at the median, 16.3 M in all. Under the routines' 13 laws alone 5 compositions are
smaller than their parts: the laws that fire across a seam are found on the compositions, not carried over from the
routines.

**Against the `let` the engine keeps.** Substituting duplicates `g`'s body where `f` uses the parameter more than once,
so the substituted form is compared with the engine's own, module instructions, each form under the laws proposed on
its own terms (31 for the `let` form, 738 for the substituted one, so the gap is substitution and its laws together).
A parameter's uses are counted in the routine's text in `cases.txt`
(`docs/runs/2026-12-28/scripts/v18_compositions_join.py`):

| `f` uses the parameter | compositions | `let` kept | substituted | substituted smaller on | larger on | smaller of the two |
|---|---|---|---|---|---|---|
| once | 275 | 3,169 | 2,055 | 246 | 14 | 2,025 |
| twice or more | 800 | 10,416 | 9,498 | 482 | 230 | 8,108 |
| all | 1,075 | 13,585 | 11,553 | 728 | 244 | 10,133 |

Substituted and rewritten, the modules are 15.0% smaller than with the `let` kept; choosing the smaller form for each
composition gives 25.4%. Where the parameter is used once, substitution copies nothing and loses on 14 of 275. (The
800 with the `let` kept and their substituted parts happen to sum to the same 10,416 instructions; 685 of the 800 rows differ.)

**What this does and does not show.**
- The count the milestone asks for is 13 with the engine as it is, and all 13 are one degenerate shape. The step has
  work across a seam only if an operator argument is substituted, which is a change to the specialiser's spine policy,
  not to the step.
- The routines are still the 25 written as identities, so a composition is two identities joined, and 738 laws for
  1,075 terms is close to a law a term: nothing here says the laws recur on other code.
- Counts are trees and wasm instructions. No time or machine code was measured, and the engine was not changed.
- The fall with no law, the laws' firings and laws held out from the compositions they are measured on: "What the
  table step adds on compositions, apart from substitution (2026-12-28)".
