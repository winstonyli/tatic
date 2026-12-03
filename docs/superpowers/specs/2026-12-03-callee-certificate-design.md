---
status: draft
---

# Callee classes through the gate: dispatch over what a call can reach

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. `statement.rs#call_cycle` gives every closure call the
whole set of closures of its width, so a module with two closures of one width calls itself and is declined: 638 of
the test suite's 961 declined terms (639 over all census files; `docs/superpowers/plans/2026-12-02-cleanup.md`, RC1,
"Spike 2026-12-02"). They are the biggest block between the gate and retiring the model provers (RC1, RC2).

This spec makes the gate accept a module whose closure calls dispatch over a per-site **callee class** (the closures
that site can enter), with one position per lambda *occurrence*. A prototype (branch `spike-rc1-unshared`, head
3ba9b85, not mergeable) shows the reach. It does not say how the class stops being trusted. **Nothing is built.**

## What must be true at a call site (derived from the statement, before any prior art)

The statement relates the machine and the source reading. Both dispatch over a closed set `S` and answer `z` on a
callee outside it (`machine.rs#dynamic_set`, `machine/statement.rs#Ctxt`). Three facts make that sound; today the
first holds by construction and the second and third by `compile.rs`, not the gate.

- **F1, the machine is the wasm.** The real `call_indirect` enters exactly `S`, and traps outside it. Today `S` is the
  width set and wasm's typed dispatch makes F1 true. A class smaller than the width set breaks F1 unless the wasm
  itself is narrowed.
- **F2, the source reading is the term.** `S` contains every closure the interpreter can enter at the site, so `z`
  never stands where the interpreter has a value. Today `compile.rs#build` declines a module where a closure of one
  width reaches a call of another (`ir::Module::flow_widths_agree`); the gate does not check that (`PARKED.md`,
  "Closures of more than one arity in one module").
- **F3, well typed.** Compiled words are untyped, so an `Int` called returns garbage. Held by `typing.rs#well_typed`
  before the gate (`jit.rs#try_install`), fuzzed, not proved. A class cannot fix an ill-typed term.

Where F2 can come from is the design question.

## Measured facts (emulator counts are of the 747 terms that meet the cycle check)

- Acyclic by what a call's edges follow (`docs/runs/2026-12-02/scripts/rc1_classes.py --narrow`, third spike): per
  width 0 (so option d below gives 0); per site with one flow fact per function 129; per site per known call 544; per
  site with one position per lambda occurrence 747 (positions 1.9 times, at most 3.1). Known-call duplication: 572 at
  2.17 times the positions. Unsharing only positions on a cycle 157. The 203 left at 544 are mostly cycles through two
  structurally equal lambdas sharing one position, not real recursion.
- The real gate with the prototype (runs `2026-12-03-rc1u-census2`, `2026-12-03-rc1u-census-w23`; emulator
  `2026-12-03-rc1u-emu0`): of the 638 cycle-declined terms none is cyclic; 332 are Accepted at the work budget 2^21 and
  306 are over it; at 2^23, 535 and 103. No formerly Accepted term changed verdict, but none took the unshared path.
  Wasm size of the unshared modules: median 1.16 times, at most 1.7; without class tables (the class was a side table).
- **The 133 installs** (the fuzz `a_branch_that_goes_wrong_off_the_samples_is_never_installed` failed at 2^23 on its
  coverage guard, not on a disagreement). Three probe tests on the prototype, kept as the untracked patch
  `.claude/worktrees/rc1-unshared/docs/superpowers/spikes/2026-12-03-rc1-b1-fuzz-probes.patch`, ran bare (no run
  ids; the verdict tallies match the `tests.tsv` of `-census2`: 122 Accepted and 11 over budget, `-census-w23`: 133
  Accepted). The 133 wrong-arity terms are installed by `Verdict::Accepted` alone (`jit.rs#prove_install` does not
  call `kernel_verify` for it). On main the same seeds give 76 Accepted and 57 `call cycle` at both budgets
  (`-census-tests` of 2026-12-02; main at 2^23 follows from `call_cycle` running before the statement is built). So the
  cycle check's removal, not the budget, made them installable; 2^23 only removes the 11 over-budget declines that
  kept the guard green. Six seeds inspected were curried by `specialise.rs#curry` (not tallied over all 133). **They
  are Accepted under an unchecked class: sound for every input only where the class holds every callee the
  interpreter can enter, which is unproved.** Evidence is 130,318 calls on a grid with 0 mismatches and the 600-seed
  agreement loop. The finding belongs in `docs/tier-cycle/` (follow-up; the plan's "which path installs them is not
  determined" is answered here).

## Options for where F2 (and F1) come from

**Searched:** (1) the class id as an interned global: removed (a class is module data, in c a table). (2) The
occurrence registry: kept weaker, the gate counts occurrences itself (D3). (3) The conditional second build: removed,
always unshare (D2), pending the stage 2 measurement. (4) The flow pass: a per-width class gives 0 of 747, and a
syntactic class is a flow pass by another name; kept, as `ir::Flow` grown (D4). (5) The gate's width check (about 100
lines, plan "Two widths and `div`, design survey 2026-12-03") is never written; e avoids it.

- **a. A certificate the gate checks.** The compiler emits per-site classes; the gate re-derives them with its own
  flow reading and refuses a class that misses a flow. Closest to the prototype (its `flow.rs`, 144 lines). Cost: a
  second flow pass in the trusted gate restating `compile.rs`'s rules, and F1 still needs the wasm narrowed (c).
- **b. A kernel-checked containment lemma per site.** F2 proved, not computed. Needs a flow invariant in the kernel's
  terms for unshared closures that no spike has sketched, and per-site proof work against the 2^21 budget that 306
  terms already exceed. Rejected for size; parked, trigger `well_typed` proved (entry added with stage 1).
- **c. The wasm dispatches over the class.** Each distinct class gets its own table of the module's full size, filled
  with the class's members and null elsewhere; `call_indirect` names the table (a null entry traps). The closure
  word's index stays the position, valid in every table. Out of class is a trap in the code and `z` in the machine:
  F1 holds by construction and the class is the table contents, so there is no class id to trust. A guard
  (`if idx not in class then unreachable`) fails the gate's reading, which would see the width set behind it. c gives
  F1 and not F2.
- **d. Width filtering and unsharing, no class.** The status quo: 0 of 747 acyclic. Rejected by the count.
- **e. Class checked by running.** Take c, and drop F2 from the gate: accept a class the compiler guessed, and make the
  engine answer a class-miss trap of installed code by the interpreter. The theorem says machine equals source
  reading; a value from the code is a value the reading produced without once answering `z`, and every in-class step
  of the reading is the interpreter's (a restricted dispatch can turn a value into `z`, never change one), so the
  value is the interpreter's. A too-small class costs a rerun, never a wrong answer. Cost: `JitEngine::apply`'s
  contract moves from "traps agree with the interpreter's error" to "a value agrees; a class-miss trap reruns", and
  `jit.rs#is_kernel_verified` and the `Compiled` docs ("for every input") weaken likewise. Install time is stricter:
  `verify()` still refuses (`FailedVerification`) an install whose samples trap where the interpreter answers, so a
  rerun happens only off the samples. Unverified: the monotonicity above for every record kind (argued from
  `machine/source.rs#Src` and `machine/statement.rs#Ctxt`, not tested).

**Prior art as rivals.** CFA (0-CFA, k-CFA, Steensgaard) is the flow pass: a is "CFA, then check", and the emulator's
Steensgaard row loses 620 of 747 on shared positions. Typed closure conversion gives a class by type; here types are
widths only, so it is d. A per-class dispatch is defunctionalisation (Reynolds) per flow class, and c is its table
form. Deoptimisation guards (V8, HotSpot) are e's nearest relative, with a trap as trigger. What no surveyed system has
is e's proof backing: a theorem that makes every trap-and-rerun sound, so speculation can only cost time. Not read
beyond `docs/related-work/`; no claim here depends on their details.

## Design (the recommended shape: c with e; a is the alternative if e is refused)

- **D1 One class mechanism.** `Ins::CallIndirect` carries the table only; the table's declared width is the wasm type.
  The module's table list (each a sorted set of positions) replaces `dynamic_set`/`dynamic_sets` and the `dynamic`
  argument of `machine.rs#callees`; `call_cycle` runs over the same sets, so a class that closes no cycle is acyclic
  by the existing check, which stays as the invariant. The table list moves out of the header `Item::Text` that
  `jit/lower_wat.rs` writes into typed module data carried by `CompiledFragment`; `print.rs` prints it and
  `call_indirect $tbl (type $tyW)`, so the gate reads the printed text.
- **D2 Positions.** `compile.rs#Combinators` gives every lambda occurrence its own position. Always unshare removes the
  cycle pre-check, the second build and a decision. Stage 2 measures it on the 884 terms the gate Accepts now; if
  wasm or gate work exceeds its bound, fall back to unsharing only a module that is cyclic when shared
  (`statement::call_cycle` run on the lowered records, so lower, test, rebuild), parked with that trigger.
- **D3 Reading.** The gate reads a lambda occurrence's position by counting occurrences in its owner's body in the
  traversal order the source reading already uses; the compiler's registry is checked against that count
  (`gate.rs#build` already compares records to the term), not trusted.
- **D4 Flow pass** is the untrusted compiler's: `ir::Flow` (a union-find over width classes, with the argument,
  parameter, result and return edges) grown to per-site, per-occurrence classes. Under e its output is a hint; quality
  sets coverage, never soundness. `Module::flow_widths_agree` stays through stage 2: it keeps an always-trapping
  mixed-width module from installing (`verify()` would refuse it anyway), and the new classes subsume it.
- **D5 Engine.** `JitEngine::apply` answers a class-miss trap (wasmtime's indirect-call-to-null trap code) by the
  interpreter and counts it in `jit.rs#Stats` (a `reruns` field). Other traps (stack, memory, a real error) keep
  today's handling, so no rerun is run on exhaustion. A term whose reruns pass a bound N is demoted to
  `NoUniversalProof`, so a class that misses on a common path is slower once, not on every call; N is set at stage 1.

## End-state fit

- **Lives in:** the table list and `CallIndirect`'s operand in `crates/tatic-wasm/src/machine.rs` and `print.rs`; the
  table's emission in `crates/tatic/src/jit/lower_wat.rs`; the class pass in `jit/ir.rs` (`Flow`) and `compile.rs`;
  the occurrence count in `proof/gate.rs`; the rerun in `jit.rs`.
- **Replaces:** `call_cycle`'s whole-width over-approximation (its edges follow classes; the check stays as the
  invariant); the by-width derivation of `dynamic_sets`.
- **Deletes (under e):** in `gate.rs#build`, the `arities` set, its `call_arities` use and the `arities.len() <= 1`
  conjunct of `fast` (the other two conjuncts stay), plus what only they used; at stage 3, `flow_widths_agree`, its
  call at `compile.rs:198` and `flow_probe_tests.rs`; once stage 2 passes, RC1's model provers and `jit.rs#kernel_verify`,
  then RC2's scope API and `scripts/check/lemma_param_check.sh`. The `PARKED.md` entry "Closures of more than one
  arity in one module" loses its gate-guard half; it stays for the curry and nested-call half. The fuzz guard above is
  rewritten: its "wrong arity reaches no proof" outcome was the cycle check declining a sound term, so it asserts
  agreement and a count of installs, and a mutant class (a member dropped, reached only off the samples like the
  fuzz's `OFF_SAMPLE` 777 branch) must show installed then rerun in `stats`.
- **Avoids adding:** the term-level width check (about 100 lines) that a would need.
- **Adds:** the per-site class in `Flow` (a delta, untrusted), the occurrence count (about 30, trusted), table
  printing and the table list (about 40, trusted, counted with the printer), the rerun (about 20).
- **Parks (same commit as stage 1):** real recursion stays cyclic; the conditional second build (D2); b. Docs to fix
  when built: `docs/TOUR.md` (tables, the class pass), `docs/tier-cycle/` for the findings.

## Decision needed

**Where F2 comes from.** Recommended: **e**, with c (the wasm is narrowed, not optional under a or e) and always
unshare per occurrence. It adds no checker, makes a wrong class cost time, and removes the width check; the price is
D5's contract. Not recommended: **a**, a second flow reading in the gate; **b**, kernel lemmas; **d**, width only.

## Stages and pass conditions

1. **Tables and the rerun, no narrowing.** Per-class tables with every class the width set; the table list moved to
   typed module data; `JitEngine::apply` reruns on a class-miss trap. Pass: `bash scripts/check/all.sh`,
   `proof/tests/baseline.rs#VERDICTS` unchanged, wasm bytes unchanged except the table declarations (goldens
   regenerated and diffed; the table cost is measured here), the mutant test above, a stack-exhaustion trap that does
   not rerun, and a two-width module that is Accepted or falls back.
2. **The class pass and unshared positions.** Pass: on the 638 cycle-declined terms of the test suite the gate Accepts
   at least what the prototype did (332 at 2^21, 535 at 2^23, none cyclic); the compile fuzz and the over-application
   fuzz pass with the rewritten guard; the 884 formerly Accepted terms keep their verdicts, with wasm and gate work
   within a bound set from stage 1's table measurement (1.2 times median is a guess to revise there).
3. **Delete.** Remove the guard, `flow_widths_agree`, then the provers and the scope API as their own plan (RC1, RC2),
   once the install census shows prover-only installs equal to the named residue: the 13 `div` terms and the
   over-budget terms. Retiring then sends them to the interpreter, and the fuzz's `universal_proof_count > 0` and
   `kernel_verified_count > 0` assertions change with it.

## Open risks

- **Real recursion stays cyclic** under every class; cutting a real cycle is sound under e (the code traps on the cut
  edge) but costs a rerun on every run that takes it, so it is not a goal.
- **A real-error trap** (divide by a variable zero) keeps today's handling, so it does not run twice.
- **Unmeasured:** the code size of tables, the cost of unsharing on modules that never needed it, per-site proof work
  against the budget (the census shows the 2^21 and 2^23 counts only).

## Out of scope

The work budget (306 terms are over 2^21 and 103 over 2^23: a statement-size question, not a class one; both budgets
are reported at every stage); `div` (13 terms, `PARKED.md`, "Div as a partial row"); two-width modules beyond what e
frees; curried-at-two-widths calls; capturing real recursion as a cycle-free class; changing `well_typed`; the miner
and the kernel's proofs.
