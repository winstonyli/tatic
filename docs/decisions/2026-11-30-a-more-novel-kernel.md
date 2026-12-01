# A more novel kernel than a small dependent type theory? (survey, 2026-11-30)

Question (from the user, p4): not a commitment to a sequent core, but whether a more novel kernel would serve the
goals better than one built on prior work. Read-only survey: a grounding pass over the kernel and its consumers, three
designs derived from tatic's own data, a web survey of eleven rival systems, one adversarial judge per design and a
completeness critic (workflow `wf_737c3bf6-dc0`). Nothing was built or measured; every cost below is an inference.

## Finding

- **No new core earns its migration yet.** All four reviewers reached this independently. Each design re-claims the
  lemma speedup the current kernel already has (lemmas as `Free` parameters, `docs/tier-cycle/`, "Lemmas as kernel
  parameters"), none has a "current kernel plus definitions" control arm, and none was tested at width 64, on closures
  or on the heap relation.
- **The one missing mechanism is checked definitions.** A `Const` is a postulate and never reduces
  (`crates/tatic-kernel/src/reduce.rs`, `Node::Const` is returned as is), so goal 2's vocabulary growth has no kernel
  mechanism (`PARKED.md`, "Proposer targets beyond ranking": "waits on a way to check conservative definitions").
- **What the goals use:** Pi/Lam/App, `Sort` 0-3, `Id`/`Refl`/`J`, `Sigma` (machine frames), `Free` parameters with
  `check_open`, and the deterministic work count (`within_work`). W/Sup/WRec had no consumer outside the kernel's own
  tests, so they are deleted on their own (r2), whichever extension follows.
- **Where a conventional type theory costs tatic:** bits are Church terms, so case splits and induction are restated as
  hypotheses (`GoodBool`, `GoodNat`, and `GoodBool0` because the kernel is not cumulative); one target operation is
  spelled four times in a `Row` (kernel meaning, `Dom`, Rust `value`, printed line); `PrimOp` is a builtin operator set;
  rule proofs run at width 4 while the JIT runs at 64. Doc 19 names the premise (builtin `Int` operators and a fixed
  target) as the largest gap (`docs/tier-cycle/`, "Status against the goals and the vision (2026-11-26)").

## Designs weighed

| design | closest rival | verdict |
|---|---|---|
| Equational sequents, `Θ ; Δ ⊢ s = t` with `def`, `split`, `ind`, `compute`, theory morphisms | ACL2/Nqthm; Specware, Maude views | unsound as written: a recursive `def` such as `f(x) = f(x) + 1` proves `0 = 1`, and every fuel loop is recursive; `Δ` is not a resource logic |
| Proofs as runs (K1): first-order theories with oriented rules, a proof a case tree closed by evaluation | ACL2; OBJ/CafeOBJ | sound with a measure checker it does not count in its trusted lines; loses types, `Sigma` frames and higher-order terms; per-op morphisms prove template compilation, not the gate's optimised equivalence |
| Graded sequent, `Δ ⊢ e : A @ r` with usage 0/1/ω and a work grade | QTT (Idris 2), Granule; calf (unverified) | linear bits cannot state `x & x = x`; the tick count measures reduction order, not the target's cost; no induction over all fuel, so the per-fuel statement does not vanish |

The rival survey (Metamath Zero, Dedukti, K and matching logic, Andromeda 2, Lean 4, CompCert and CakeML, ACL2 and
Isabelle code generation, QTT and Granule, Abella, egg, Coq's `vm_compute` and reflection) found no system that covers
the vision. Dedukti and Andromeda give "no builtins" and vocabulary by rules, MM0 and K the machine as a theory, QTT and
Granule resources as grades, egg learned equalities; none gives one process that computes, compiles and verifies. A
sequent core is justified only if resource grades must be checked by the kernel itself; an indexed type at term level
would not need a new core. calf, MMT, Milawa and OBJ were judged from memory, not fetched.

## Decision (pending)

The user's next step was to compare two extensions of the current kernel before any new core (q1 against q2): checked
non-recursive definitions with unfolding, and an open rule set admitted by checks for typing preservation and
termination or confluence (Dedukti's shape). A new core is reconsidered only if both fall short, and then at width 64
with a fuel loop, a partial row and a soundness fuzz, judged against the definitions arm. The cheapest kill for the two
novel sequent designs is a paper check: state the all-fuel simulation statement and `x & x = x` in the calculus.

### q1 against q2 (survey, 2026-11-30)

Read-only: a grounding pass, one design per option plus a novel one, a judge each and a completeness critic. Nothing was
built or measured.

- **They are ordered steps, not rivals.** A rule needs a named head, and the kernel has none: operators are inlined
  lambda circuits. A definition is a rule with no pattern arguments, so q2 presupposes q1. q2 also meets two costs q1
  does not: the `GoodBv` guards (a neutral `x` has no witness to rewrite under) and width (rules are proved at widths
  3 and 4, the JIT runs at 64). q2 is parked until a consumer needs equations the kernel cannot derive.
- **q1's unfolding has no consumer.** Production lemmas are opaque theorems used as `Free` parameters
  (`crates/church-bv/src/rewrite/plan.rs`, `shared_lemma`); nothing would unfold them. What q1 reduces to is a closed
  theorem table: bodiless checked entries that replace `Free` lemma parameters and let `discharge` (test-only today) and
  the scope stack go. Delta is added only when a computational definition has a consumer.
- **Soundness hole to close first:** an entry checked under one set of postulates and used under another with a
  different `Const` of the same index. Admission needs a closure rule (entries mention only entries) or entries keyed by
  their `Globals` prefix. The cache path binds a cached statement with no proof, so admission there means a recheck.
- **It does not serve goal 2's vocabulary:** a theorem table is trivially conservative. The PARKED gap ("Proposer targets
  beyond ranking") stays open.
- **Weighed and rejected (novel):** a certificate map of closed proved instances keyed by normal form. It needs closed
  proofs (so q1 first), closed Church terms already meet by beta, and it adds order-dependent state to an append-only
  kernel.
- **Deciding spike (3-4 h, not run):** step 0, a kernel unit test of the closure hole; step 1, `define(statement, proof)`
  with an env switch in `shared_lemma` between the `Free` and table paths, on the median `held_15` law and one Accepted
  gate row, counting retired instructions over the check phase only, kernel ticks and proof bytes, in rotated A/A
  batches of at least 4. Kill on an unsound step 0; narrow to "deletion only" if the count gain is within the A/A
  spread.

### The theorem table spike (s1, 2026-11-30)

Branch `spike-s1`, not merged. `Postulates::prove(statement, proof)` checks a closed proof against the globals as they
stand and pushes the statement as an entry; `LEMMA_TABLE=1` makes `shared_lemma` add each lemma that way (a `Const`)
instead of binding it as a scope parameter (a `Free`).

- **Step 0: no hole.** With theorems stored in `Globals` itself, the G1/G2 worry above does not arise: each builder reads
  a `Const` as its own entry, every entry was checked against the entries before it, and `Globals` only grows. Five
  kernel tests pin it (a wrong proof, a forward or self citation and an open statement or proof are refused; a theorem
  proved in one clone gives nothing in a diverged clone). The hole belongs to a table kept apart from `Globals` (the
  Spaces design), which is not needed.
- **Step 1: 3.5% fewer instructions.** `church-bv proof-cost-split` on the first 60 laws of `held_15` (58 proved),
  icount pinned to CPU 4, batches of 4 rotated A B B A: the `Free` arm's medians 19.97 G and 19.95 G, the table arm's
  19.26 G and 19.25 G; each batch spread at most 0.25% (max/best). Both arms prove the same laws with the same proof
  node counts. The law-check phase is about 1% of the run (50 ms of 4.5 s in both arms), so the saving lies in building
  (inference, not profiled: `check_open` rebuilds the context of every live parameter at each call, and abstracts the
  term over them).
- **Not measured:** an Accepted gate row, kernel ticks per phase, and proof bytes after closing. A closed proof that
  cites the table needs the table shipped beside it, and `bin.rs` writes no `Const`; with the cache path (`p = None`)
  the entry is a postulate, not a theorem.

### What blocks q2: the guard, not the width (t2, 2026-11-30)

- **Width is plumbing.** Every shipped rule (19 built-in, 35 promoted) is proved by `prove_rule` and checked at n = 64,
  the slowest in 389 ms (run `2026-11-30-t2-all-at-64`; a bitwise and a carry rule at 4 to 64 in
  `2026-11-30-t2-prove-widths`, the carry rule's proof growing from 2 k to 38 k nodes). A plan already proves a rule at
  its own width (`prove_rule` with the plan's n, keyed by width in `shared_lemma`), so one instance per width the JIT
  uses closes the gap. A sampled evaluation (`2026-11-30-w64-probe`: edge values and seeded random inputs, widths 1 to
  64) found no shipped or mined rule false at any width from 2, and no held-out law false at 16, 32 or 64. Two held-out
  laws are false at widths 2 and 3 and true from 4 (shift-depth constants), so admission at widths 3 and 4 alone could
  pass a rule that needs a larger width; none was found.
- **The guard is real.** All 35 promoted rules are proved through the `GoodBv` skeleton (the two closed ones too, with one
  unused variable). The kernel has no eta (`conversion_has_no_eta`) and a Church bit has no case principle, so an
  equation is justified only for canonical words; admitting it as conversion at a neutral `x` would assume canonicity
  the kernel cannot prove. Removing the guard needs a native `Bool` with a case eliminator and a native `Bv` with eta
  or projections (a native `Bool` alone leaves `GoodBv`), or trusting canonicity from the metatheory (inferences, not
  built).
- **Unexamined, possibly larger:** a rule's left side is a Church term, and beta under a neutral `x` may leave no redex
  to match; confluence of the rules with beta is untouched.
