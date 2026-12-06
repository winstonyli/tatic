# The sequent paper check (2026-12-06)

Origin: `docs/decisions/2026-11-30-a-more-novel-kernel.md`, "Decision": the cheapest kill for its two novel sequent
designs is to state the all-fuel simulation statement and `x & x = x` in each calculus. This is that check, on paper
only (research workflow `wf_82b4266c-a05`, fact-checked by a second agent). Nothing was built or run: every proof
sketch and size claim below is an inference. The origin doc gives each calculus one table row, so every rule here is a
reconstruction, listed as gaps G1 to G11.

## Result

- **Graded sequent, `Δ ⊢ e : A @ r`: closed.** It can state both theorems, but every grade in them is 0 or ω and
  nothing reads a grade, so it buys nothing over the current kernel. Grades would pay only for a statement nobody has
  asked for (a work-bound simulation, linear memory).
- **Equational sequent, `Θ ; Δ ⊢ s = t`: open, weakly.** It states and sketches both theorems once completed with G1
  to G7 and G10. Its edge over a kernel with native Nat, Bool and Bv is built-in congruence (which deletes
  `cong_lemma` and J) and a width-free `x & x = x`. Its unresolved risk is the soundness of recursive `def`, which G5
  repairs only by adding a trusted structural-recursion check.
- **Next step: none (decision j1, 2026-12-06).** The graded design is closed and the equational one is parked
  (`PARKED.md`, "An equational sequent core, `Θ ; Δ ⊢ s = t`"). The live question would be a cost comparison against
  native Nat/Bool/Bv, which needs a prototype of at least one side, for a core the origin doc already decided against.

## The two statements, as they are today (read in source)

- **All-fuel simulation** (`crates/tatic-wasm/src/machine/statement.rs`, proof in
  `crates/tatic-wasm/src/machine/sim.rs`). A telescope of 14 + m binders: head `N`, `gn : GoodNat N`, `R`, `z`, `Mem`,
  `al`, `nx`, `ld`, `st`; tail `d`, `a_1..a_m`, `mu`, `km`, `ks`, `rel`. The law is
  `(Pi a mu. km a mu = ks a mu) -> N H timeout Bm (frame a..) mu km = N Hs ts Bs a.. mu ks`. Induction over fuel is the
  hypothesis `GoodNat N` (`good_nat` in `crates/tatic-wasm/src/machine/prog.rs`), not a rule: the kernel has no
  inductive types. The proof applies `gn` to a motive that re-quantifies the telescope, walks both sides in lockstep
  (`Sim::sim`), and uses `cong_lemma` (J) on each branch. Call cycles are refused by `call_cycle`.
- **`x & x = x`** (`bitwise_law_k`, `k_var_law` in `crates/church-bv/src/rewrite/values.rs`). Shape
  `Pi x:Bv_n. GoodBv x -> Id(Bv_n, and x x, x)`; the proof eliminates the `GoodBv` witness into n bits and each bit by
  case, so it grows with n. `GoodBv` is needed because the kernel has no eta and a Church bit has no case principle
  (origin doc, "The guard is real"). The rule itself is not in `PROMOTED`; that the generic route proves it is
  inferred, not run.

## Equational sequent

Gaps filled:

- G1: `Δ` holds typed variables and assumed equations.
- G2: terms are higher-order (lambda, application, beta). The statement is in continuation form (`km`, `ks`), so
  first-order ACL2 terms cannot state it.
- G3: `ind` generalises the induction hypothesis over all of `Δ` except `N`.
- G4: datatypes are declared in `Θ`; `split` and `ind` are schemas generated from a declaration.
- G5: `def` is admitted only if structurally recursive on one argument. This is a trusted check, and the cheapest
  repair of the origin doc's objection (`f(x) = f(x) + 1` proves `0 = 1`).
- G6: `R`, `Mem`, `al`.. and `z` are fresh symbols in `Θ`.
- G7: `compute` is convertibility under beta and `def` unfolding.
- G10: `rel` is a universally quantified equation and G3 makes the induction hypothesis quantify over it, so `Δ` must
  hold ∀-closed equations and the judgment needs an implication or `Pi` over equations. This moves the calculus from a
  plain equational logic toward a dependent one.

Theorems:

- `x & x = x` at one bit: `Θ ; x : Bit ⊢ and x x = x` by `split x` and two `compute` leaves. The width-free form needs
  words as lists and a `zipand` by structural recursion, proved by `ind`. That is a different theorem from the
  kernel's `Bv_n`: it changes the data model of words.
- Simulation: define `runM` and `runS` by structural recursion on `N`; the judgment is
  `Θ+ ; a.., mu, km, ks, (rel : forall a mu. km a mu = ks a mu), N : Nat ⊢ runM(N, frame a.., mu, km) = runS(N, a.., mu, ks)`,
  proved by `ind N` generalised over `a`, `mu`, `km`, `ks`, `rel`. Congruence is free, so `cong_lemma` and J go, and
  induction is a rule, not a postulate.
- Cost: the trusted base moves rather than shrinks. The interpreter and both step functions become definitions in `Θ`,
  and the kernel's J is replaced by a checker for G1 to G5 and G10.

Why only weakly open: the origin doc already names the cheaper route, a native `Bool` with a case eliminator (a native
`Bv` with eta or projections would also remove `GoodBv`). No further paper check answers anything; the next test is
the cost comparison in "Result".

## Graded sequent

Gaps filled:

- G8: the calculus is dependent (`Id`, graded `Pi`, `Sort`); equalities cannot be stated otherwise.
- G9: `r` is a grade in a semiring, not a term.
- G11: an inductive `Nat` with an eliminator. The origin doc's "no induction over all fuel" gives no reason and QTT
  (Idris 2) has inductive types, so this check grants it, as it granted `ind` to the equational design.

Theorems:

- `x & x = x`: type occurrences count at grade 0 in QTT (from memory of its rules, no source fetched), so
  `Pi (x:ω Bv_n). Id(Bv_n, and x x, x)` states it. The origin doc's objection "linear bits cannot state `x & x = x`"
  fails at the statement level. The proof is today's case split with grade tags.
- Simulation: `R`, `Mem`.., `z`, `d` at grade 0; `a..`, `mu`, `km`, `ks`, `rel` at ω, since both sides use them more
  than once (a grade-1 `mu` would reject the statement). The fuel `N` is a term and a grade is not, so tying `N` to a
  work grade needs grade-indexed types, which the origin doc does not define; without them fuel and `r` are two
  counters for one fact.

No grade is consumed in either statement, which is the reason it closes.

## Reach

"Can state" and "buys nothing" are checked against the three source files named above, for the calculi as
reconstructed here. They claim nothing about a design specified differently. Unverified: every proof sketch, the
structural-recursion acceptance of `runM(S N) = Bm (runM N) ..`, every size comparison, and the rivals the origin doc
names (calf, Granule), which were not consulted.
