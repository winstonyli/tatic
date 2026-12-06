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

## Decision

Decided 2026-11-30 (w1): no new core; church-bv's lemmas become theorem entries of one table ("Adopted: the
lemma table", below). q2 stays parked (`PARKED.md`, "Mined rules as kernel conversion rules (q2)").

The user's next step was to compare two extensions of the current kernel before any new core (q1 against q2): checked
non-recursive definitions with unfolding, and an open rule set admitted by checks for typing preservation and
termination or confluence (Dedukti's shape). A new core is reconsidered only if both fall short, and then at width 64
with a fuel loop, a partial row and a soundness fuzz, judged against the definitions arm. The cheapest kill for the two
novel sequent designs is a paper check: state the all-fuel simulation statement and `x & x = x` in the calculus.
That check was done on 2026-12-06 (`docs/decisions/2026-12-06-sequent-paper-check.md`): the graded design is closed,
the equational one stays weakly open.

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

Branch `spike-s1` (517fa32, deleted; its diff is `docs/superpowers/spikes/2026-11-30-s1-theorem-table-spike.patch`,
and the exe copies the run scripts name were deleted with it). Its kernel half is on main (7064a87); its `LEMMA_TABLE`
switch was superseded by w1. `Postulates::prove(statement, proof)` checks a closed proof against the globals as they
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
- **The saving grows with the job: 6.9% at 250 laws.** The same A B B A rotation on the first 250 laws, 3 runs a batch
  (run `2026-11-30-v3-icount250`): the `Free` arm's medians 76.79 G and 76.62 G, the table arm's 71.38 G and 71.40 G;
  each batch spread at most 0.6% (max/best). Single runs took 23 s against 18 s wall and peaked at 4.9 against 4.3 GB
  (`2026-11-30-v3-pcs250-a`, `-b`). 1000 laws hit the 14 GB cap in the `Free` arm (`2026-11-30-v3-pcs1000-once`).
- **About 30% of it is not keeping the proofs (x2).** A `Free` arm that drops only the `persist` of each lemma proof
  (the one thing the table arm skipped besides the scopes), against the `Free` arm, rotated A C C A on the same 250
  laws (run `2026-11-30-x2-icount250`; `docs/runs/2026-11-30/scripts/x2_icount250.sh`, patch
  `docs/runs/2026-11-30/patches/x2-no-persist-probe.patch`): medians 76.73 G and 76.53 G against 74.98 G and
  75.07 G, 2.1% fewer; each batch spread at most 0.7%. The table saves 6.9%, so about 4.8 points come from the scopes
  and `check_open` (inference: the two effects are taken as additive). The adopted table keeps no proof outside tests.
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
- **Matching** is examined in the next section (v2); confluence of the rules with beta is untouched.

### Matching under beta (v2, 2026-11-30)

A throwaway probe (deleted; nothing kept) normalised the left and right sides of 7 rules at widths 4 and 8, with `x`
and `y` as `Free` words, built through `Term::eval` and `ops_for` as a plan builds them.

- **No operator survives normalisation.** Every operator opens its operands' Church tuples, so beta fuses a left side
  into one bit circuit stuck on `x`'s eliminator: two lambdas, then `x` applied to a motive and a continuation that
  opens `y`. No normal form of an inner operator occurs verbatim inside the outer one, because beta substitutes the
  outer operator's continuation for the inner one's. A conversion rule keyed on a left side would never fire on a
  normalised term; it must match a bodiless operator constant before normalisation (a theorem-table entry, tied to its
  circuit by a bridge theorem: inference, not built). Only first-order verbatim matching was tried here; a higher-order
  pattern with the continuation as a metavariable was surveyed in x3 and rejected.
- **Some rules need no rule:** `shldist`, `shldistxor` and `shrdistand` have equal normal forms on both sides at
  widths 4 and 8; checked by the kernel for every shipped rule in the next section (x1).

### Rules that hold by conversion (x1, 2026-11-30)

17 of the 54 shipped rules (11 built-in, 6 promoted) are proved by `Refl` alone, for every word, with no `GoodBv` guard:
the kernel checks `λx y. Refl(lhs) : Pi x y : Bv n. Id Bv lhs rhs` under an empty context at widths 4, 8 and 64 alike
(run `2026-11-30-x1-refl-b`, probe `docs/runs/2026-11-30/patches/x1-refl-probe.patch`). They are the ten shift
distributions over `add`, `sub`, `and`, `or` and `xor`, `shl1(0)` and `shr1(0)`, `sub(-1, x) = xor(x, -1)`, and six
promoted rules over constants, `lt` against `0` or `-1` and `sub` against `xor(x, -1)`. At width 64 each checks in
under 125 ms, the bitwise ones in under 1 ms. The other 37, true rules among them, are refused, so `Refl` is not
accepting everything.
- **For q2:** these 17 need no conversion rule; the kernel already identifies their sides, guard or no guard. What q2
  would add is the other 37.
- **For the prover:** `prove_rule` now tries `refl_law` before its other routes (z1, 2026-11-30), so these 17 get a
  proof with no case split, under the same statement as every rule law. On the 250-law kernel check it changes no
  answer (244 checked, 6 not proved) and no work beyond the noise: new against old was -0.6% and -0.06% in rotated
  batches whose level wandered 2.3% between the two old ones (run `2026-11-30-z1-icount250`, about 72 G each), since
  each rule lemma is built once per width.
- **The rules that need reasoning grow with width:** `cancelr`'s left side is 428 DAG nodes at width 4 and 4004 at
  width 8 (a 4.4e9-node tree at width 4) against a right side of 1, so a matcher on the circuit would face shapes that
  grow with n.

### A higher-order matcher (x3, survey, 2026-11-30)

Can a rule fire on the beta-normal circuit if its left side is a higher-order pattern, with the continuation as a
metavariable, so q2 needs no operator constants? By reading and hand derivation (a survey workflow; no matcher built,
no normal form run through `nf` beyond v2's): practically no, and it would not unblock q2 if it worked.
- **It is not pattern matching.** A pattern `?K S0 S1` applies a metavariable to compound arguments, outside Miller's
  fragment, so it is beta-matching with an unknown continuation; it needs a tie-break for the maximal abstraction, and
  no standard confluence criterion covers such left sides. Matching under beta is undecidable in general (Loader) and
  decidable with eta (Stirling), but the kernel has no eta, so neither result transfers (from search summaries, not
  read).
- **Beta erases what it would match.** In `shl1(add x y)` the inner `add` loses a bit, so no instance of `add`'s
  pattern is left to find, the same erasure v2 saw for first-order matching.
- **The decisive point:** the rules whose sides differ after normalisation are the ones that need canonical words
  (`and(a0, F)` normalises to `a0` applied to a continuation, not to `F`), which no matcher supplies; the rules that do
  not need it are already `Refl` (x1). A matcher covers neither set.
- **Cost, had it worked (guesses):** full normalisation of every candidate subterm, losing `conv`'s laziness; left
  sides growing with width (x1's `cancelr`); 300-500 trusted lines.
- **Every surveyed system (Dedukti, Agda, Rocq, Lean, Isabelle) keys a rule on a rigid head symbol,** which is the
  bodiless-constant route; Lean and Isabelle keep simp rules outside the kernel as untrusted proof producers, which is
  what church-bv does now.
- **One novel shape survived, unbuilt:** decide the 8 operators' identities by conversion on canonical bits, reducing
  each output bit to a reduced ordered BDD so equal circuits get equal forms. It would delete rules for those operators
  entirely, but it needs eta for bits (binder types `conv` does not carry), puts canonicity in the trusted base, and
  makes mined rules over the 8 operators redundant, against Goal 2. An offline probe (BDD per output bit for the 54
  rules at widths 4-32, with the deepest shift recorded, since `add(shl_k x, y)` may blow up) would test its cost, not
  its soundness.

### Canonical bits in conversion (y2, survey, 2026-11-30)

Could conversion decide the 8 operators' identities by reducing each output bit to a reduced ordered BDD? A survey
workflow with an adversarial pass per angle; the sizes are computed (`docs/runs/2026-11-30/scripts/rules_bdd.py` and
`shift_stress.py`, tables in `docs/runs/2026-11-30/y2/`), the rest is reading and inference.
- **Size is not the blocker.** Under an interleaved order (x0, y0, x1, ...) all 54 shipped rules have equal per-bit
  BDDs at widths 4 to 64, the 37 non-`Refl` ones included, and the negative controls differ. Bitwise and shift rules
  grow about 2n nodes, `add` about 1.5n^2 (6240 nodes per side at 64), `subdist` is the largest (35,737 per side at
  64). The concatenated order blows up (`add` 262,124 nodes at 16; 12 of 54 rules past a 1.5M cap at 16).
- **The order cannot suit every term.** `add(shl_k x, y)` grows 1.6-1.85x per shift step (753,696 nodes for both
  sides at width 32, k = 12); an order skewed for k fixes one such term but not a shared word at spread shifts. A
  multiplier from the 8 operators grows about 2.4x per bit. The shipped rules nest `shl1` at most 2 deep.
- **Soundness is the blocker.** The rules need the Boolean case equations (`b C a a = a`, two tests commuted) and
  product eta for words, not just function eta; these hold only in a parametric model of this theory (predicative, with
  `Id`/`J`, `Sigma` and postulates), which the repo does not have. Conversion carries no types, so matching a `Bool0`
  case by its shape would also fire on a term of another type with the same spine; making it typed amounts to a native
  `Bool`. Decidable eta for sums is known for simply typed calculi only.
- **Goal 2:** a conversion that decides every fixed-width law over the 8 operators leaves held-out M nothing to
  measure there; the miner would keep width-free rules, rewrite direction, other operators and vocabulary (q1). The
  JIT gate gains nothing: it builds both sides from one row's meaning and has no algebraic step.
- **Shapes that survive:** BDDs as an untrusted oracle for the miner (no trusted code); a reflected checker (a
  Church-coded circuit syntax and a theorem `check s1 s2 = T -> eval s1 = eval s2` in the lemma table, sound without
  canonicity; its cost and typing are in "The reflected checker's cost (b1, 2026-11-30)"); a postulate `Pi b: Bool0. GoodBool b`, which would make the 37 rules
  unguarded theorems with no kernel change but rests on the same unbuilt model and is a postulate without a proof.

### The reflected checker's cost (b1, 2026-11-30)

What would the reflected checker cost per BDD node if conversion ran it? A workflow modelled the kernel in Python
(`docs/runs/2026-11-30/scripts/b1/`: `kern.py` mirrors `reduce.rs` and `hc.rs`, untyped, with node-keyed memos in one
region and `tick` as the work counter; tables in `docs/runs/2026-11-30/b1/`), with an adversarial review that reran it.
- **The model is calibrated.** At widths 4 and 8 its `Refl` check proves exactly the 17 rules x1 proved. It counts no
  `infer` and memoises slightly more than `hc.rs`, so it undercounts a little. Fitted to x1's log, a tick costs 82-137 ns.
- **The kernel's memo as the computed table (M1): ruled out.** Church-coded apply on Scott-coded levelled BDDs grows
  4x per bit (`cancelr`: 11.8k, 51.9k, 210k, 839k ticks at widths 2-5, rerun), 20k-58k ticks per BDD node by width 6,
  against a budget of about 10^3. The memo keys on syntactic thunks, not BDD values (inference, not isolated).
- **Explicit tables in Church code (M3): ruled out.** Persistent tries for the unique and computed tables cost 3.4k-23k
  ticks per apply entry, rising with id width; a cheaper-table variant failed its control and was not debugged.
- **A certificate (M2) fits in ticks only.** When the proof supplies every intermediate node as a literal and the
  kernel checks each gate call, the check costs 54-88 ticks per apply entry at every width (rerun at 4 and 8). At
  width 64: `cancelr` 7.18M ticks (about 1.0 s), `doublechain` 10.0M (about 1.4 s), `subdist` about 70M (5.5-9.9 s,
  extrapolated from 16 and 32 at 4.2x per doubling). Not counted: the bridge from `eval s1 = eval s2` to the law's
  form, type checking, the soundness proof, and a certificate of 96k-182k nodes per law. On the 17 rules `Refl` already
  proves M2 is worse (`shldistand` 414k ticks against 4.1k), so it could only pay on the other 37.
- **Typing blocks all three.** The models are untyped. The kernel is predicative and non-cumulative, so a fold that
  returns a BDD eliminates into `BDD_i`, one universe up; each gate level lowers a universe, and a circuit of depth
  about 3n needs about 3n universes, against the Sort 0-3 in use. The soundness fold into `Assign -> Bool` hits the
  same wall. Read and reasoned, never built.
- **Verdict:** the reflected checker as specified is ruled out at width 64. It would need an encoding that never
  eliminates into BDDs, or a new universe mechanism; neither is known.

### Kernel acceleration elsewhere (b2, survey, 2026-11-30)

Is there precedent for a decision procedure inside conversion? A survey with an adversarial review; Lean's source was
fetched and read, the rest is marked.
- **Lean 4** computes `Nat` natively: `reduce_nat` in `type_checker.cpp` covers succ, add, sub, mul, pow, gcd, mod,
  div, beq, ble, land, lor, xor and both shifts, firing only when both operands whnf to literals (read). Literals are
  bignum nodes. `nat_lit_to_constructor` expands one to `Nat.zero` or `Nat.succ` one step at a time, only when a
  recursor needs it, and `is_def_eq_offset` relates `n` to `succ x` (read). The kernel trusts that the native functions
  agree with the prelude's definitions; lean4lean checks this (summary). The trusted addition is about 250 lines plus
  GMP (inference). Known issues: a 2021 proof of False through a division-by-zero mismatch (summary); Lean 4.34's
  numeral cap and the GMP 6.3.0 floor after older GMP gave unsound results (#14849, #14833, read).
- **`bv_decide`** bit-blasts, has an external SAT solver emit an LRAT proof, and checks it with a verified checker run
  as compiled code, because the reference manual calls kernel reduction of it infeasible (read). The result enters as
  an axiom per proof: the untrusted-oracle shape plus trust in the compiler, not a checker run by conversion.
- **Coq/Rocq** primitive `int63`, `float64` and arrays come with specification axioms that `Print Assumptions` lists
  (summary). **Agda** checks that a builtin's definition really defines the primitive (doc summary).
- **What they share:** native work on closed values of one base type, with trusted agreement to a logical definition.
  None decides an open, universally quantified equality (inference).
- **For tatic:** native `Bv` literals alone decide only closed instances, and every shipped law has free variables, so
  they buy nothing. The form that would decide laws is a native BDD equality on reflected circuit syntax, with a
  postulated soundness theorem: about 300-500 trusted Rust lines (inference). `reduce.rs` cannot see the global table
  and `Const` never unfolds, so the hook needs a reserved `Const` range or a new `Node` variant (about 15 match sites in
  the kernel crate, counted only).

### Whether a native check could drop the guards (2026-11-30)

Could c2 (the native BDD check of b2's last bullet) prove the 37 non-`Refl` rules without `GoodBv`? Read, with an
adversarial review; one probe in b1's model.
- **No, by any route.** An unguarded law `Pi x y. Id(Bv_n, l, r)` specialised at `x := mk a` (free `a_i : Bool0`) and
  projected at one bit gives an unguarded case equation such as `a C (a C u v) v = a C u v`, which conversion does not
  decide. So every unguarded proof of such a rule contains a Boolean case-equation postulate, whatever the checker or
  encoding (inference). Nothing in the repo implies it; it is consistent only relative to the parametric model y2 names,
  and `Job::replay` rejects a postulate in the table. It is plausibly weaker than c3 (`Pi b. GoodBool b`): c3 implies
  it, but the converse would need `b` at a `Sort1` motive (inference).
- **The bridge is the lesser guard.** Turning `eval s` into `l x y` for an opaque `x` needs product eta, which
  `GoodBv` gives; function extensionality would also do. The case equations are the guard that cannot be avoided.
- **Product eta alone buys one rule.** With each word built as `mk` of free bits, conversion proves 18 rules at widths
  4 and 8 against 17 for opaque words; the one gained is `ltmax`
  (`docs/runs/2026-11-30/scripts/b1/mk_refl.py`, untyped model). The other 36 need the case equations.
- **So c2's laws stay guarded,** and its gain over `prove_rule` is at most the 6 of 250 held-out laws z1 left unproved
  plus speed; the 6 are below.

### The 6 held-out laws z1 left unproved (f1, 2026-11-30)

Which laws are they, and why does nothing prove them? `rule_set_kernel_check` now prints `NONE <law>`; runs
`2026-11-30-f1-unproved-b`, `-why` (a reverted per-law print of the normal forms and `Pair::parse`) and `-cap12`, on the
first 250 laws of `held_15.txt` with no mined rules, as z1.
- **All 6 are true and over the 8 operators:** exhaustive at width 4, 20,000 random points at 8 and 64
  (`docs/runs/2026-11-30/scripts/truth6.py`). None used up the rule budget. Every one has a `shr1` beside `add` or `sub`.
- **The whole-term machine proof refuses them for two reasons, neither the prover's reach.** Their normal forms all
  parse as lagged pairs (lag 1, one at 2) and pass the cheap screen.
    - Four exceed the carry cap: 7-12 carries per side against `CARRY_CAP` 10. With `CARRY_CAP=12` all four are
      proved and kernel-checked (CHECKED 248 of 250), at 6 min 8 s against 2 min 43 s and 7.2 against 4.3 GB peak
      commit (one run each, at machine load, so the time is a wall reading only).
    - Two have a bare variable side (`z = ...`), which `Pair::bare_root` refused because the lagged side's output
      `and(true, z)` does not convert to `z` (no eta; doc 11's lagged machine notes this). A bit-by-bit eta step on
      `GoodBool`, as `division.rs` already takes, closes it: g2 (2026-11-30) adds that step to `tree_proof` and drops the
      refusal, and both laws are proved and kernel-checked at widths 1 and 4, either way round (test
      `bare_variable_sides_are_proved`). Rerun on the same 250 laws at ab834a4 (h2, runs `2026-11-30-h2-cap10b` and
      `2026-11-30-h2-cap12`): CHECKED 246, the 4 unproved being the over-cap laws, and 250 of 250 with `CARRY_CAP=12`
      (39 against 76 s wall, 4.1 against 7.2 GB peak commit, one run each).
- **Raising the cap in the mining loop changes nothing (g1, 2026-11-30):** the counted gate (run
  `2026-11-30-g1-carrycap`, salts 1-3, both arms the f87d183 build, B with `CARRY_CAP=12`) gives M 343 and held-out
  3562 in both arms, the same rules in 9 of 9 loops, and walk counts equal; match and op counts differ by under 0.02%.
  Job CPU is 752 against 739 s (+1.8%, at 92-95% machine load, so a wall reading only). With mined rules the four
  over-cap laws are reached otherwise or are outside the gate's held-out sets (not separated), so the cap stays 10.
- **For the BDD question:** existing machinery reaches all 6, so a native check (c2) proves no held-out law here that
  a cap or an eta step does not.

### The table at the JIT gate (v3, 2026-11-30)

Not worth extending, by reading (no gate row was run with and without a table).
- The gate has no lemma parameters to replace: `gate` checks a closed term with `holds` (`check` under an empty
  context) inside `within_work`, and no gate file calls `check_open`, whose rebuild of live parameters is the inferred
  source of s1's saving.
- Its lemma-shaped terms (`cong_lemma`, `choose_fn`) are already closed, and closedness is what made the gate's check
  cheap (`docs/tier-cycle/`, "The gate's branch step made linear (2026-11-13)": check at depth 128 fell from 4.64M to
  113k). A `Const` citation would need non-empty globals at every check and give up the closed proof the gate ships.
- The one place a table might pay is the fallback's lemmas that inline `J` per use (`cong1`, `trans_proof`, `cong_n`,
  `transport` in the gate's postulates), which serve only the NotCovered tail.

### u1 against u3: positions or content hashes (2026-11-30)

- **u1, the positional table, at its smallest:** keep `Postulates::prove`; `Lemmas` holds one `Postulates` (not an
  `Option`: an empty one checks as `holds` does); a built lemma is `prove`d, a cached one `push`ed as a postulate under
  today's exe-identity trust. Deleted: the scope stack, `bind`/`open` in church-bv, the `LEMMA_TABLE` switch and the
  test-only `discharge`; about 15-25 lines, not counting test rewrites. The checker gains no line (the `Const` rule
  exists), and the kernel loses nothing: `crates/tatic`'s universal proofs keep scopes, `Free` and `check_open`.
  (2026-12-05: the universal proofs are gone; the scope API (`Scope`, `Binder`, `open`/`bind`/`close`/`abandon`, `check_open`,
  `infer_open`) was deleted in the commit `kernel: delete the scope API (its last user, universal.rs, is gone)`; `Node::Free` followed in the commit `kernel: delete Node::Free (no producer since the scope API)`.)
- **Weighed and cut from u1:** a kernel `lam_const` and a `close` that fold the table back into one closed term (about
  22 builder lines), and a `postulated` set with a job flag (nothing would read it). A test that replays the table,
  `prove`ing each stored proof in order into a fresh `Postulates`, audits every entry with no kernel code; it gives up
  only the closed-term size pin (`whole`) in the machine's tree-proof test.
- **u3, a content-addressed table, not now.** The workable shape names a theorem by a hash of its statement alone
  (statements are closed Church terms: `bin::write` refuses `Const` and `Free`), resolves hash to position in
  `Postulates`, and leaves the checker positional. It pays for sharing across builds and concurrent writers, which
  nothing needs: loops share `lemmas.bin` in turn and sweeps keep one file per lane. A hash is a name and a checksum,
  not evidence; rechecking imported proofs would give back most of the cache's saving, since kernel checks are 73-77%
  of serving lemma time (`docs/tier-cycle/`, "Miner speedups (2026-10-11)"). It would add a second namespace (key to
  hash) and delete nothing.
- **Additive later, if a consumer appears:** key the persistent cache by a digest of the statement (blake3 over
  `bin::write` bytes; no stable content hash exists today, and `exe_identity`'s `DefaultHasher` is not stable across
  Rust releases). No change to u1 is needed first. Parked (`PARKED.md`, "A statement digest as the lemma cache's key
  (w3)").

### Adopted: the lemma table (w1, 2026-11-30)

u1 at its smallest, on main. `Postulates::prove` (from the spike, with its five tests) is the kernel's only change; the
checker is untouched. A church-bv job's `Lemmas` holds one `Postulates`: `shared_lemma` adds a built lemma with
`Lemmas::prove` and a cached statement with `Lemmas::postulate`, and returns the entry's `Const`. Deleted: the scope stack
(`params`), `discharge`, the `LEMMA_TABLE` switch and every scope call in church-bv; `lemma_param_check.sh` keeps them out.
(2026-12-05: with the scope API and `Node::Free` deleted that guard has nothing left to catch; it was replaced by `one_prover_check.sh` in the commit `check: one_prover_check replaces lemma_param_check; stage 3 result`.)
The test-only `replay` proves every kept proof again into a fresh table and refuses a postulate; it replaces the
discharge tests, and the machine's tree-proof pins keep their outer sizes and digests, losing only the closed-term size
(`whole`). Suite: church-bv 205 passed, kernel 119 (run `2026-11-30-w1-tests`); a `rule-set-kernel-check` on 60 laws
checks the same 58 with no cache, writing one and loading it (`2026-11-30-w1-cache60`).

### A conversion cut in the case tree (k1, 2026-11-30)

The BDD direction's last live idea: before splitting a node of a case lemma (`lemma_tree`), ask the kernel's own
conversion whether `F_j` and `G_j` already agree with the remaining bits unknown, and close the node with `Refl` if so.
No trusted code; a miss costs only time. Probe (patch `docs/runs/2026-11-30/patches/k1-j2-probe.patch`, reverted):
`tatic_kernel::def_eq` at every inner node, on the first 250 laws of `held_15.txt` with no mined rules, as h2; runs
`2026-11-30-k1-cut0` (off), `-cut1` (cut, split order lead 0 on unguarded sides) and `-cut2` (lead k, carries first);
guarded sides keep lead k and their `absurd` cut in both.
- **The cut fires but does not pay.** All three check the same 246 laws with otherwise identical output. Leaves fall
  from 397,626 to 237,978 (lead 0, -40%) or 249,944 (lead k, -37%), on 347k-350k conversion tests; lemma build time
  rises from 9.6 s to 63.6 s and 55.5 s, and wall from 52 s to 115 s and 96 s (one run each at about 90% machine load,
  so wall is a reading; the build delta accounts for the wall delta within about 9 s).
- **Unguarded sides cut well, guarded sides do not:** unguarded leaves fall 74% (46,068 to 12,060, 34% of tests
  cut) but build time still goes 1.15 to 3.14 s; guarded leaves fall 36% with 12.8% of tests cutting, at 8.4 to
  60.5 s. A test costs about 83 µs on an unguarded side and 176 µs on a guarded one, against about 25 µs a leaf.
- **The ceiling is small whatever the order or depth limit:** all leaf work is 9.6 s of a 52 s run, and the leaves
  the cut closes are worth about 3.9 s (7.5% of wall) even with tests that cost nothing. The logs carry no per-depth
  data, so a depth-limited test was not measured; it can recover at most that ceiling.
- **Split order (a ruling made mid-probe):** the decision named "an order chosen by a BDD". A BDD of the lemma's
  equation is constant true under every order (each lemma is a true equation on every cofactor), so it cannot rank
  orders; the probe compared the two orders `lemma_tree` already supports instead. Order does matter (unguarded cuts
  11,719 at lead 0 against 7,137 at lead k), through syntax, not semantics. A BDD of each side as a proxy for when
  cofactors become convertible is untested; the ceiling above bounds what it could buy.
- **Dispositions of the BDD direction (k1):** the untrusted BDD oracle for the miner is held behind the triggers of
  `PARKED.md`, "A width-free decider for the loop's eight operators" (a served width above 4, or goal 3 wanting a
  width-free truth signal): the miner proves rules at width 4 only and the pool route already tests truth
  exhaustively there. The native BDD check in conversion (c2) is decided against for now: it cannot drop the guards
  ("Whether a native check could drop the guards (2026-11-30)") and existing machinery reaches the 6 held-out laws
  that motivated it (f1, h2). The case-equation postulate is decided against for now: it rests on a parametric model
  nothing in the repo approaches, `Job::replay` refuses postulates, and the cost it would remove (the guard plumbing)
  was never measured apart from the gate evaluation at the leaves that this probe shows is the real cost. The
  conversion cut itself is decided against. Entries: `PARKED.md`, "BDD checks and cuts in the case lemmas".

### A leaf budget for the carry cap (j2, 2026-11-30)

A case lemma of `add_tree_law` has 2^(inputs + carries) leaves per side, so its cost is set by the sum, not by the
carries alone. j2 replaced the per-side carry cap (`CARRY_CAP`, default 10) with one budget on that sum:
`tree_bits` (env `TREE_BITS`, default 14, then 16 by p1 below), read through `Pair::bits` (inputs plus the larger side's carries) by every
screen of a machine pair: `tree_encoding`, the join's scoring-mode screen and the class table's verdict key.
- **Why 14:** it is the largest `Pair::bits` any accepted pair reached under the carry cap of 10, over the 460 pairs
  of the 250-law held-out check and 270,888 pair events of a salt-1 gate sweep (run `2026-11-30-j2-nvp-sweep`). The
  two screens disagreed on 8 of those events, all one shape (width 4, 3 inputs, 9 and 11 carries): the bit budget
  admits them.
- **The screen alone is neutral:** gate `2026-11-30-j2-screen-only` (salts 1-3, the miner's `classify` keeping its
  old per-side carry check) has rules the same in 9 of 9 loops, M 343 and held 3562 as cap 10. The 250-law held-out
  check (`2026-11-30-j2-held250`) checks 246, as at cap 10: the 4 laws that need `CARRY_CAP=12` (f1, h2) need more
  than 14 bits too.
- **`classify`'s screen is dropped (l1):** `classify` skipped any law with a side over the carry cap, so it never
  became a straggler or a guard. Screening it on pair bits instead (l2, gate `2026-11-30-j2-treebits`) changed the
  laws the mine saw: rules the same in 0 of 9, M 345 and held 3622 against 343 and 3562, work -11 to -16%. Deleting
  the screen (l1), so an over-budget law becomes an unproved straggler, gives rules the same in 9 of 9, M 343 and
  held 3562 (gate `2026-11-30-l1-noscreen-22g`). Kept l1: the lower held-out, and one screen fewer.
- **The gate's memory:** l1's first gate (`2026-11-30-l1-noscreen`) hit the wrapper's 14 GB commit cap (peak 14,349
  MB); a mine thread then failed to commit stack pages, which Windows reports as a stack overflow, so all three B arms
  died. Salt 3 alone peaked at 4.9 GB with the same rules (`2026-11-30-l1-overflow-repro`); the rerun at 22 GB peaked
  at 13.7 GB. Three-salt gates sit near the default cap (j2's peaked at 13.4 GB).
- **16 bits prove the last 4 (n2, 2026-12-01):** the 250-law held-out check at HEAD 0997d4f (the first 250 laws of
  `held_15.txt`) checks 246 at `TREE_BITS=14` (the 4 left are the over-cap laws of f1), and 250 at 16 and at 18.
  The cost is large for 4 laws: wall 69 s to 135 s (18: 169 s; one run each at 88-100% machine load, so a reading)
  and peak commit 4.0 to 7.2 GB (runs `2026-12-01-n2-bits14`, `-bits16`, `-bits18`).
- **Adopted: 16 (p1, 2026-12-01):** gate `2026-12-01-p1-bits16` (salts 1-3, one HEAD eb5dd94 exe, B with
  `TREE_BITS=16`): rules the same in 9 of 9 loops, M 343 and held 3562 in both arms, job CPU 1030 s against 1047 s
  (+1.6%), peak commit 14.5 GB at a 20 GB cap. The gate's held-out bands do not see the 4 laws; the kernel check does.
  The default is 16.
- **What 16 costs the kernel check (q1, 2026-12-01):** on the same 250 laws, retired instructions rotated 14, 16, 16,
  14, 2 runs a batch on CPUs 0-5 (run `2026-12-01-q1-icount`, `docs/runs/2026-12-01/scripts/q1_icount.sh`): 14 has
  batch medians 73.7 G and 72.2 G, 16 has 135.3 G and 134.0 G, so 16 does 1.84x the work (spread 0.2-0.6% within a
  batch, 2% between batches of one arm). Most of it is the 4 newly proved laws' case trees, an inference from the
  gate's +1.6% job CPU, where those laws are absent. The confirming timed pair was refused twice (machine busy,
  `2026-12-01-q1-timed14`, `-timed16`), and 4 times more after a wait for a quiet machine (`2026-12-01-r1-1-t14` to
  `-r1-4-t16`). Timing it was then dropped (s2): the count is the verdict, and the wall ratio stays n2's loaded reading
  of about 2x.
