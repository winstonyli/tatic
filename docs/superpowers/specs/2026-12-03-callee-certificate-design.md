---
status: draft
---

# Callee classes through the gate: dispatch over what a call can reach

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. Of the 1849 distinct terms the install census saw,
638 are declined only because `statement.rs#call_cycle` finds a cycle: it gives every closure call the whole set of
closures of its width, so any module with two closures of one width calls itself (`docs/superpowers/plans/2026-12-02-cleanup.md`,
item RC1, "Spike 2026-12-02"). Those terms are the biggest block between the gate and retiring the model provers
(RC1, RC2).

This spec makes the gate accept a module whose closure calls dispatch over a per-site **callee class** (the closures
that site can enter), with one position per lambda *occurrence* where hash-consing would make a cycle. A prototype
(branch `spike-rc1-unshared`, head 3ba9b85, not mergeable) shows the reach. This spec asks how the class stops being
trusted, which the prototype did not do. **Nothing is built.**

## What must be true at a call site (derived from the statement, before any prior art)

The statement relates two things at a closure call: the machine, and the source reading. Both dispatch over a closed
set `S` and answer `z` on a callee outside it (`machine.rs#dynamic_set`, `machine/statement.rs#Ctxt`). Three facts
make that sound; today the first holds by construction and the second and third by `compile.rs`, not the gate.

- **F1, the machine is the wasm.** The real `call_indirect` enters exactly `S`, and traps outside it. Today `S` is the
  width set and wasm's typed dispatch makes F1 true (`machine.rs#dynamic_set`: a wrong type traps). A class smaller than
  the width set breaks F1 unless the wasm itself is narrowed.
- **F2, the source reading is the term.** `S` contains every closure the interpreter can enter at the site, so `z`
  never stands where the interpreter has a value. Today the width rule gives it: `compile.rs#build` declines a module
  where a closure of one width reaches a call of another (`ir::Module::flow_widths_agree`), and the gate does not
  check that (`PARKED.md`, "Closures of more than one arity in one module": a mixed-arity module's code traps while
  the term answers, and both sides answered `z`, so it was accepted).
- **F3, well typed.** Compiled words are untyped, so an `Int` called or a closure added returns garbage. Held by
  `typing.rs#well_typed` before the gate (`jit.rs#try_install`), fuzzed, not proved.

A class narrower than the width set needs F1 and F2 for a set the compiler chose. Where F2 can come from is the
design question (D1).

## Measured facts (all emulator counts are of the 747 terms that meet the cycle check)

- Acyclic by what a call's edges follow (`docs/runs/2026-12-02/scripts/rc1_classes.py --narrow`, third spike): every
  closure of the width 0; per width 0; per site with one flow fact per function 129; per site per known call 544; per
  site with one position per lambda occurrence 747. The 203 left at 544 are mostly cycles a run takes through two
  structurally equal lambdas sharing one position (181), not through real recursion. Known-call duplication 572, at
  2.17 times the positions; unsharing only positions on a cycle 157; a union-find flow (Steensgaard) 127 shared, 747
  unshared. Positions rise 1.9 times over these terms (27,578 to 53,109), at most 3.1.
- The real gate with the prototype (fourth spike, runs `2026-12-03-rc1u-census2`, `-w23`; emulator `-emu0`): of the 638
  cycle-declined terms none is cyclic; 332 are Accepted at the work budget 2^21 and 306 are over it; at 2^23, 535 and
  103. No formerly Accepted term changed verdict (none took the unshared path). Wasm size of the unshared modules:
  median 1.16 times, at most 1.7 times; the class was a side table, not wasm.
- **Part 1, the 133 installs** (three probe tests added to `compile_fuzz.rs` on the prototype worktree, kept as an
  untracked patch there, not committed; run ids none, they ran bare). The fuzz `a_branch_that_goes_wrong_off_the_samples_is_never_installed` fails at
  2^23 on its coverage guard ("function, wrong arity: never reached the no proof gate"), not on a disagreement: every
  agreement assertion before it passed for all 600 seeds. The 133 wrong-arity terms (44 function, 41 tail loop, 48
  non-tail) are installed by **`Verdict::Accepted`** of the gate; the model provers fail on all 133, so `kernel_verify`
  decides none. They are well typed: `specialise.rs#curry` rewrites the two-argument closure to unary ones (a
  once-applied `\x. \y.` is a partial application, which the interpreter also answers with a value), so the proved term
  has no wrong arity. **The budget is not the cause.** On the prototype at the default 2^21 the gate already Accepts 122
  of the 133 and declines 11 over budget; 2^23 adds those 11. On main, with no prototype, the gate Accepts 76 at both
  budgets (21 function, 30 tail loop, 25 non-tail) and declines 57 as `call cycle`, identical at 2^21 and 2^23. So
  the test's "no proof" outcome on main was the cycle check declining a sound term, not a budget; the prototype removes
  the cycles and the guard has nothing left to count. No installed term is unsound that I could find: the 133 agree
  with the interpreter on 130,318 calls over a grid of 46 values per argument (every third of -60..60, and 775 to
  779 around the off-sample 777), 0 mismatches. That is evidence on a grid, not a proof; the proof of every input is the
  kernel's, over the curried term, plus `spec_check`'s trace for the rewrite.

## Options for where F2 (and F1) come from

**Searched:** (1) the class id, as an interned process-wide number: removed (the prototype's static; a class is a
property of the module, so it is module data, or in option c a table, never a global). (2) The occurrence registry
(per owner, its lambda occurrences in build order): kept in a weaker form, the gate counts occurrences itself as it
reads the term, so the compiler's log is not data the gate reads (D3). (3) The two-compile path: tried deleting it by
always unsharing; not measured over the 1849 terms, and it changes every golden, so kept as a decision (D2). (4) The
flow pass: tried a per-width class (no pass), 0 of 747; a syntactic class (closures created in the same function)
has no measurement and is a flow pass by another name. Kept. (5) The width check the gate would need (about 100
lines, `docs/superpowers/plans/2026-12-02-cleanup.md`, "Two widths and `div`, design survey 2026-12-03"): removed by
option e below. Nothing else removed.

- **a. A certificate the gate checks.** The compiler emits per-site classes; the gate re-derives them from the term
  with its own flow reading and refuses a class that misses a flow. Closest to the prototype (its `flow.rs` is 144
  lines). Cost: a second flow pass in the trusted gate, about the size of the width check, and F1 still needs the
  wasm narrowed (c) or the class equal to the width set. The gate's flow must be the interpreter's flow, so it is a
  second place where `compile.rs`'s rules are restated.
- **b. A kernel-checked containment lemma per site.** The statement carries "every closure that reaches here is in
  `S`" as a theorem about the source reading. Strongest, and the only one whose F2 is proved, not computed. It needs
  a flow invariant stated in the kernel's terms for hash-consed or unshared closures; the spike has no sketch of it,
  and each site adds proof work against the 2^21 budget that 306 terms already exceed. Rejected for size now; kept
  as the end state if `well_typed` is ever proved.
- **c. The wasm dispatches over the class.** Each distinct class gets its own table of the module's full size, filled
  with the class's members and null elsewhere; `call_indirect` names the table (wasm has multiple tables; a null entry
  traps). The closure word's index stays the position, valid in every table. Out of class is a trap in the code and
  `z` in the machine: F1 holds by construction and the class is the table contents, so there is no class id to
  trust. Code size: one element segment of |class| entries per class plus a table declaration, against the 1.16
  times already paid for unsharing; not measured. It replaces `dynamic_sets`' by-width derivation with by-table.
  A guard (`if idx not in class then unreachable`) is the alternative form; it fails the gate's reading, which would
  see the width set again behind it, so c means tables. c gives F1 and not F2.
- **d. Width filtering and unsharing, no class.** The width set is the class. Gives F1 and F2 for free, and leaves
  0 of 747 acyclic (per width). Unsharing makes every site reach more positions, not fewer. Rejected by the count.
- **e. Class is checked by running (not used by any surveyed system).** Take c, and drop F2 from the gate: accept a
  class the compiler guessed, and make the engine treat a trap of installed code as "answer it interpreted"
  instead of as an answer. The theorem says machine equals source reading; a value from the code is a value the
  reading produced without once answering `z` for a closure call, and every in-class step of the reading is the
  interpreter's (a restricted dispatch can turn a value into `z`, never change one), so the value is the
  interpreter's. A too-small class costs a trap, then a rerun, never a wrong answer. A wrong-width callee traps on
  the typed call, so the width check of the gate and the mixed-arity guard become unneeded too. It deletes the
  checker, not adds one. Cost: `JitEngine::apply`'s contract moves from "traps agree with the interpreter's error" to
  "a value agrees; a trap reruns", and a class that is wrong shows as a slow path, not a failure. Unverified: that
  the source reading's restricted dispatch is monotone in the sense above for every record kind (the argument is
  from `machine/source.rs#Src` and `machine/statement.rs#Ctxt`, not a test); the fuzz would need a mutant class
  (drop a member) to show the rerun.

**Prior art as rivals.** CFA-based devirtualisation (0-CFA, k-CFA, Steensgaard) is the flow pass: option a is exactly
"CFA, then check" and the emulator's Steensgaard row shows it loses 620 of 747 on shared positions. Typed closure
conversion (Minamide, Morrisett, Harper) gives each closure a type that names its environment, so a call site's
class is its type; here the types are width only (`well_typed` is simple types), so it gives option d. Defunctionalisation
(Reynolds) replaces a closure by a tag and calls by a `case` over the tags; a per-class dispatch **is**
defunctionalisation per flow class, and option c is its table form, which wasm makes cheaper than the case chain the
machine model prints (`machine.rs`, the dispatch chain folded over the set). Deoptimisation guards in JITs (V8,
HotSpot) are the nearest relative of option e: a speculation checked at run time with a fallback. What none of them has
is that the fallback is decided by a proved statement about the rest of the code, so speculation can only cost time.
I did not read any of them for this spec beyond what `docs/related-work/` already surveys; no claim here depends on
their details.

## Design (the recommended shape: c with e; a is the alternative if e is refused)

- **D1 One class mechanism.** `Ins::CallIndirect` carries the width and a table; the module lists its tables, each a
  sorted set of positions. The machine reads the table as `dynamic_set` reads the width set today; `callees` and
  `call_cycle` run over the same sets, so a class that closes no cycle is acyclic by the existing check, which stays
  as the invariant (`machine/statement.rs#call_cycle`). One table of the width's whole set remains the default for a
  site the flow pass does not narrow.
- **D2 Positions.** `compile.rs#Combinators` builds shared positions, then, only when the module's call graph over
  width sets has a cycle (`ir.rs#flow_widths_agree` is the nearest existing pass over the same flow), builds again
  with one position per lambda occurrence. A module that is acyclic when shared is byte for byte as today, so no
  golden moves and no verdict changes for the 884 terms the gate Accepts now.
- **D3 Reading.** The gate reads a lambda occurrence's position by counting occurrences in its owner's body in the
  traversal order the source reading already uses; the compiler's registry is checked against that count
  (`gate.rs#build` already compares records to the term), not trusted.
- **D4 Flow pass** is the untrusted compiler's: a 0-CFA over `ir.rs` to a fixpoint, per call site and per
  occurrence. Under option e its output is a hint; its quality sets coverage, never soundness.
- **D5 Engine.** `JitEngine::apply` answers a trap of installed code by the interpreter and counts it
  (`jit.rs#CacheEntry` stats). `verify()`'s sample check is unchanged and still refuses an install whose samples
  trap where the interpreter answers.

## End-state fit

- **Lives in:** the table list and `CallIndirect`'s operand in `crates/tatic-wasm/src/machine.rs` and `print.rs`; the
  flow pass and the second build in `crates/tatic/src/jit/` (a new `flow.rs`, `compile.rs`); the occurrence count in
  `proof/gate.rs`; the rerun in `jit.rs`.
- **Replaces:** `call_cycle`'s whole-width over-approximation (its edges now follow classes; the check stays as the
  invariant). The width-only dispatch derivation of `dynamic_sets`.
- **Deletes (under e):** the mixed-arity guard in the gate's `fast` (`gate.rs#build`) and the term-level width check
  the two-width survey priced at about 100 lines, never written; `PARKED.md`, "Closures of more than one arity in one
  module" (status moves to done by e); and, once stage 2 passes, RC1's model provers and `jit.rs#kernel_verify`, then
  RC2's scope API and `scripts/check/lemma_param_check.sh`. The fuzz guard `a_branch_that_goes_wrong_off_the_samples_is_never_installed`
  is rewritten: its "wrong arity reaches no proof" outcome was the cycle check declining a sound term, so it asserts
  agreement and a count of installs, and a mutant class (a member dropped) must fall back, not disagree.
- **Adds:** the flow pass (about 150 lines, untrusted), the occurrence count (about 30, trusted), table printing (about
  40, trusted, read by the gate through the records it already trusts), and the rerun (about 20).
- **Parks (same commit as the first stage):** real recursion stays cyclic (a mutual self-application is a cycle under
  every class); the over-budget 306 (separate question, below). Docs to fix when built: `docs/TOUR.md` (new `flow` stage
  and tables), `docs/tier-cycle/` for the findings.

## Decisions needed

- **Where F2 comes from.** Recommended: **e**, the class checked by running (c plus a rerun on a trap). It adds no
  checker, makes a wrong class cost time, and removes the width check; the price is the engine contract in D5. Not
  recommended: **a**, the certificate (a second flow reading, about 100 lines trusted, restating `compile.rs`); **b**,
  kernel lemmas (too large now); **d**, width only (0 of 747).
- **Whether the wasm is narrowed.** Recommended: yes, per-class tables (c). Without it F1 fails (the code enters a
  width-matching callee outside the class while the machine answers `z`), so this is not optional under a or e; it is
  a choice only if the user picks d.
- **When to unshare.** Recommended: only when the shared module is cyclic (D2). Alternative: always, which removes
  a code path and changes every golden and costs positions on modules that never needed it (cost over all terms not
  measured). Unsharing only positions on a cycle is out: 157 of 747.
- **Unshare by occurrence or duplicate per known call.** Recommended: per occurrence (747, 1.9 times the positions)
  over known-call duplication (572, 2.17 times).
- **The work budget.** Recommended: leave `proof/gate.rs#MAX_GATE_WORK` at 2^21 in this work and report both
  budgets in every stage; 306 terms (32% of the 638) are over it and 103 at 2^23, which is a statement-size question
  (shrink the statement, or raise the cap against the 0.3 to 0.5 s the cap bounds), not a class question.
- **Retire the model provers when.** Recommended: after stage 2, not before: the 889 prover-only installs would
  otherwise run interpreted. RC1 stays held until then.

## Stages and pass conditions

1. **Tables and the rerun, no narrowing.** Per-class tables with every class the width set; `JitEngine::apply` reruns on
   a trap. Pass: `bash scripts/check/all.sh`, `proof/tests/baseline.rs#VERDICTS` unchanged, wasm bytes unchanged
   for acyclic modules except the table declarations (goldens regenerated and diffed), and a mutant test where a
   table drops a member falls back to the interpreter's answer.
2. **The flow pass and unshared positions.** Pass: on the 747-term corpus the gate Accepts at least what the
   prototype did (332 at 2^21, 535 at 2^23, none cyclic of the 638), the compile fuzz and the over-application fuzz
   pass with the rewritten guard, no formerly Accepted verdict changes, wasm median under 1.2 times on the unshared
   modules.
3. **Delete.** Remove the guard, then the provers and the scope API as their own plan (RC1, RC2), after the install
   census shows none installs only through them.

## Open risks

- **Soundness rests on `well_typed`**, fuzzed, not proved (F3). A class cannot fix an ill-typed term.
- **Option e's monotonicity** (above) is argued, not tested; stage 1's mutant test is the first evidence.
- **Real recursion stays cyclic** under every class; choosing a class to cut a real cycle is sound under e (the code
  traps on the cut edge) but a trap on every run that takes it, so it is not a goal.
- **A trap that is a real error** (divide by a variable zero) now runs twice; its cost is bounded by the interpreter's
  own limits, and the answer is the interpreter's.
- **Unmeasured:** the code size of tables, the cost of unsharing on modules that never needed it, the second build's
  compile time, per-site proof work against the budget (the census shows the 2^21 and 2^23 counts only).
- **The evidence for F2's absence in the prototype is weak.** It checked no class: 152,160 runs on small integers saw
  no callee outside a set (shared and unshared), and the 133 off-sample terms agreed on 130,318 calls. Neither is a
  proof that the flow pass never misses a flow.

## Out of scope

The work budget; `div` (13 terms, `PARKED.md`, "Div as a partial row"); two-width modules beyond what e frees;
curried-at-two-widths calls; capturing real recursion as a cycle-free class; changing `well_typed`; the miner and the
kernel's proofs.
