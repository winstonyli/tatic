---
status: done
---

# Callee classes through the gate: dispatch over what a call can reach

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. `statement.rs#call_cycle` gives every closure call the
whole set of closures of its width, so a module with two closures of one width calls itself and is declined: 746 of
the 748 terms the gate still declines in the test suite's census (run `2026-12-03-gatecov-census-fr`: 1058 of 1806
Accepted, 2 over the work budget; the plan `docs/superpowers/plans/2026-12-02-cleanup.md`, RC1, has the 638 and 108
that make the 746). They are what is left between the gate and retiring the model provers (RC1, RC2).

This spec makes the gate accept a module whose closure calls dispatch over a per-site **callee class** (the closures
that site can enter), with one position per lambda *occurrence*. Two throwaway spikes show the reach (Measured
facts); neither makes the class checked. **Nothing is built.**

## What must be true at a call site (derived from the statement, before any prior art)

The statement relates the machine and the source reading. Both dispatch over a closed set `S` and answer `z` on a
callee outside it (`machine.rs#dynamic_set`, `machine/statement.rs#Ctxt`). Three facts make that sound; today the
first holds by construction, the second by the gate's width check and the third by `typing.rs`.

- **F1, the machine is the wasm.** The real `call_indirect` enters exactly `S`, and traps outside it. Today `S` is the
  width set and wasm's typed dispatch makes F1 true. A class smaller than the width set breaks F1 unless the wasm
  itself is narrowed.
- **F2, the source reading is the term.** `S` contains every closure the interpreter can enter at the site, so `z`
  never stands where the interpreter has a value. Before stage 2, `S` was the width set and the gate showed, by its own reading
  of the term, that no call reaches a closure of another width: `widths.rs` (stage 2 turned it into `gate/reach.rs`, seeded with positions), a union-find
  over value slots seeded with each lambda's arity (its module doc has the soundness argument). That reading already
  groups the slots a closure can move between; it keeps only the widths.
- **F3, well typed.** Compiled words are untyped, so an `Int` called returns garbage. Held by `typing.rs#well_typed`
  before the gate (`jit.rs#try_install`), fuzzed, not proved. A class cannot fix an ill-typed term.

Where F2 can come from is the design question.

## Measured facts (emulator counts are of 747 terms, the census's 746 and one more)

- Acyclic by what a call's edges follow (`docs/runs/2026-12-02/scripts/rc1_classes.py --narrow`, third spike): per
  width 0; per site with one flow fact per function 129; per site per known call 544; per site with one position per
  lambda occurrence 747 (positions 1.9 times, at most 3.1).
- The first prototype (compiler-side classes, before the width check; runs `2026-12-03-rc1u-census2`,
  `2026-12-03-rc1u-census-w23`): of its 638 cycle-declined terms none cyclic; 332 Accepted at the work budget 2^21,
  535 at 2^23. Wasm size of the unshared modules: median 1.16 times, at most 1.7, without class tables.
- **Stage 0, f's rule in the gate's reading** (patch `docs/superpowers/spikes/2026-12-03-f-reach-spike.patch` on
  b9d8b53; runs `2026-12-03-freach-r21b`, `2026-12-03-freach-r23`, suite `2026-12-03-freach-s21b`): all 746 acyclic
  (636 nested, 110 flat); largest class 2 positions, at most 3 fixpoint passes. Accepted 435 at 2^21 (311 over the
  budget) and 643 at 2^23 (103 over); the 1058 Accepted terms keep their verdicts at both. Positions 26,823 to
  52,349 (1.95 times, at most 3.1); on the 1058, 1.15 times. **What it does not show:** the wasm still dispatched by
  width and both sides of the pairing read one class, so `Accepted` there is against a class-restricted model, and a
  class too small would also read acyclic (no control with a cyclic class was run). 3 terms had an empty class (a
  dead over-application in an ill-typed fixture), read as "calls nothing".
- **Stage 0's suite, triaged** (g3, 2026-12-04; the spike rebuilt with
  `docs/superpowers/spikes/2026-12-04-f-reach-triage-and-split.patch`; runs `2026-12-03-freach2-t1`, `-t4`, `-t5`,
  `2026-12-04-freach2-verify1`, `-verify2`). None of the 11 failures is a regression of the rule. Five pinned the old
  encoding: a site ordinal, the width operand (two tests) and two work-count goldens (13 census rows move, all still
  `Accepted`; a dispatch of width 64 costs 303,620 where it cost 966,609). One golden WAT gains a function, one per
  occurrence. Four pinned sharing: a record both called and passed as a value no longer exists; exchanging two
  registry entries must exchange their occurrence numbering too, and is then `Rejected` again (without it the reading
  declines, never `Accepted`); the own-position case of the pairing needed a new fixture; the store-order mutant's
  record was reachable only through an entry parameter (the finding below). `a_closure_cycle_is_not_covered` had its
  cycle only through the width's whole set and is rightly `Accepted`; a control whose class edges close a cycle is
  declined by `call_cycle`. **One finding, kept (decided 2026-12-04, D1):** an empty class is an empty
  table, so a mutated record reached only through an entry parameter is `Accepted` where main gives `Rejected(Walk)`
  (main puts every `Pointer` record of the width in the set). The record is dead only if no closure reaches an entry
  parameter, which rests on F3.
- **Gate work** (g4): quadratic in the unshared position count, and the 103 terms over 2^23 are large modules from
  one fuzz; 12 sampled fit in 2^25. On the 1058, unsharing costs 1.027 times the gate work in total (median 1.018, at
  most 1.64). `docs/tier-cycle/`, "What gate work is made of once lambdas are unshared (g4, 2026-12-04)".
- **The 133 installs.** On the prototype, 133 wrong-arity fuzz terms are installed by `Verdict::Accepted` alone
  (`jit.rs#prove_install`), and the fuzz `a_branch_that_goes_wrong_off_the_samples_is_never_installed` failed its
  coverage guard at 2^23, not an agreement. On main the same seeds give 76 Accepted and 57 `call cycle` at both
  budgets, so the cycle check's removal made them installable. **They are Accepted under an unchecked class: sound
  for every input only where the class holds every callee the interpreter can enter, which is unproved** (130,318
  calls on a grid, 0 mismatches). The probes and the tallies: the plan, RC1, "Spike 5".

## Options for where F2 (and F1) come from

**Searched:** the class id as an interned global (removed: a class is module data, in c a table); the conditional
second build (removed: always unshare, D2); the certificate (removed under f: the gate derives the class, nothing is
emitted to check); the compiler's flow pass (removed under f); `any_args` and `any_ret` (removed under f: an unknown
call is resolved through its head's class); the gate's width check (e deletes it, f makes it the class).

- **c. The wasm dispatches over the class** (common to e and f). Each distinct class gets its own table of the
  module's full size, filled with the class's members and null elsewhere; `call_indirect` names the table (a null
  entry traps). The closure word's index stays the position, valid in every table. Out of class is a trap in the code
  and `z` in the machine: F1 holds by construction and the class is the table contents, so there is no class id to
  trust. A guard (`if idx not in class then unreachable`) fails the gate's reading, which would see the width set
  behind it. c gives F1 and not F2.
- **f. The gate's own reading yields the class** (from this codebase: the reading exists since 2026-12-03). Each seed
  of `widths.rs` carries its lambda's position beside its arity; a call's class is the positions seeded in its head's
  union-find class, and "one width per class" becomes a property of the class. The gate compares, site by site, the
  table each `call_indirect` names with the class it computed, so F2 is checked (given F3), nothing is emitted for it
  to trust, and `Accepted` keeps meaning "every input". As it stands the reading is too coarse to help: every unknown
  call's arguments, and every value lambda's parameters, share one class (`any_args`), so a lambda passed through an
  unknown call that calls its own parameter reaches every such lambda, itself included. f therefore replaces
  `any_args` and `any_ret`: an unknown call joins its arguments to the parameters, and its value to the return, of
  each lambda seeded in its head's class, repeated until no class changes (a unification with a fixpoint; sound by
  the same induction, since the call can enter only those lambdas). A call whose head's class holds no lambda reaches
  an empty table (D1) and answers `z` on both sides, as main treats it today; that rests on F3, since only an entry
  parameter's class is empty in a well typed term. A nested call's later hops read their head from the earlier hop's return
  class. Rests on `well_typed` and `jit/shape.rs`, as the width check already does.
- **e. Class checked by running** (no surveyed system has its proof backing). Take c, and drop F2 from the gate:
  accept a class the compiler guessed, and make the engine answer a class-miss trap of installed code by the
  interpreter. The theorem says machine equals source reading; a value from the code is a value the reading produced
  without once answering `z`, and every in-class step of the reading is the interpreter's (a restricted dispatch can
  turn a value into `z`, never change one), so the value is the interpreter's. A too-small class costs a rerun, never
  a wrong answer. Cost: `JitEngine::apply`'s contract moves to "a value agrees; a class-miss trap reruns", and
  `jit.rs#is_kernel_verified` and the `Compiled` docs weaken likewise. The width check and its `Pointer` record rule
  are deleted (a crossed width is a class miss). Unverified: the monotonicity above for every record kind.
- **a, b, d (rejected).** a: the compiler emits classes and the gate re-derives them with a second flow reading; f
  needs neither the certificate nor the second reading. b: a kernel-checked containment lemma per site; no flow
  invariant is sketched and 306 terms already exceed 2^21; parked, trigger `well_typed` proved. d: width only, 0 of
  747.

**Prior art as rivals.** CFA (0-CFA, k-CFA, Steensgaard) is the flow pass: a is "CFA, then check", f is Steensgaard
run by the checker itself. A per-class dispatch is defunctionalisation (Reynolds) per flow class, and c is its table
form. Deoptimisation guards (V8, HotSpot) are e's nearest relative, with a trap as trigger. Not read beyond
`docs/related-work/README.md`; no claim here depends on their details.

## Design (c with f; D5 is what e adds)

- **D1 One class mechanism.** `Ins::CallIndirect(t)` names an index into the module's table list, `&[Dispatch]` with
  `Dispatch { width, members }` (members a sorted set of positions; `width` is kept because an empty table has no member
  to give it). The list replaces `dynamic_set`/`dynamic_sets` and the `dynamic` argument of `machine.rs#callees`;
  `call_cycle` runs over the same sets, so a class that closes no cycle is acyclic by the existing check, which stays as
  the invariant. The machine's one `call_indirect` arm keeps its loop, over the tables its piece's own code names (D1a),
  testing the operand against the table index (not one chain per instruction: no new ctor). The table list moves out of
  the header `Item::Text` that
  `jit/lower_wat.rs` writes into typed module data carried by `CompiledFragment`; `print.rs` prints `(table $tK n
  funcref)`, one `elem` segment per member and `call_indirect $tK` with an inline type use of the table's width (no
  `(type $tyW)` header), and the gate pairs the typed list. The width rule survives only as the test-only
  `testing/width_reach.rs#by_width`, which lowers classless IR (random-IR fuzz, hand-built fixtures).
  **An empty class is an empty table** (decided 2026-12-04): a call whose head's class holds no lambda dispatches over
  no member and answers `z` on both the machine and the source side, as main treats such a call. That rests on F3
  (entry parameters are never closures); the consequence is in Measured facts.
- **D1a The handler is per piece** (p1, decided 2026-12-04, replacing k1, a loop over every table of the module, which is
  quadratic in positions: `docs/tier-cycle/`, "What gate work is made of once lambdas are unshared (g4, 2026-12-04)").
  *Claim:* a piece's `call_indirect` arm built over the tables its own code names equals the arm built over every table
  of the module, on every operand the piece can apply it to. Steps, each on its symbol:
  1. A piece is one position's `statement.rs#Real`, which `Ctxt::real` builds from that position's `code` alone: `G::bm`
     gives `prog.rs#prog(code)` and the arm to `meaning`, and every other position appears only as a callee's `hc` (one per
     `callees(k, code, tables)` in `Ctxt::bm_bs`, built by `real(p)` from `p`'s code with `p`'s own arm) or as the entry's own
     `env` (`Br` re-enters through `restart`, the same piece). Control leaves position `k` two ways, both through the picks
     `{k}` plus `callees(k, code, tables)` that `Ctxt::table` and `direct` read: a static `Call(j)` through `calls`, and a
     `CallIndirect(t)` through the arm, whose chain for table `t` enters `tables[t].members`, each in the picks. So an arm
     is applied only by its own piece's instructions.
  2. The arm's operand `op` is, at every application, the literal `lit(n, t)` that `prog.rs#seq_step` writes from a
     `CallIndirect(t)` of that same `code` (the program is built by trusted code from the record, never read from the
     fragment). `T(code)`, `machine.rs#named_tables`, holds the `t` of every `CallIndirect(t)` `visit_ins` finds, the arms
     of an `If` and code after a `Br` included. So `op` is `lit(n, t)` with `t` in `T(code)`, and nothing else.
  3. For such an `op` the two arms are convertible once the program is reduced: the full arm folds `(op == t') chain_t'`
     over every non-empty table, and each test with `t'` other than `t` is `eq_bv` of two distinct literals, which reduces
     to false (`encoding/tests.rs#eq_bv_computes_on_literals`), leaving `chain_t` where it was. The full arm is the model
     already trusted, so a statement proved of one is a statement about the other. This needs distinct literals: `lit`
     truncates to `n` bits, the gate's `n` is 64 (`gate.rs#N`), and a module has fewer than 2^64 tables.
  4. Off `T(code)` the arms differ: the full arm answers `chain_op` where `op` is a non-empty table of the list, else `z`;
     the pruned arm answers `z`, the out-of-fuel answer, where the full one enters a callee. By steps 1 and 2 no
     application has such an `op`: the case is unreachable, not harmless.

  What the gate must hold, all of it held before p1: `shape_check` refuses a `CallIndirect(t)` with `t` past the list
  (`Rejected(Shape)`, before any statement; `prog` panics on one), so `named_tables` skips nothing a statement saw;
  `call_cycle`, the picks and the arm read the same `named_tables`, so no member the arm enters falls to `calls`'s `z`;
  and the pairing is unchanged: it compares the tables the code names with the source's, and the source side
  (`SEnv::call_dyn`, `Src::Apply`'s class) is untouched, so a retargeted operand still parts from the source. A table no
  code names is inert on both sides: no instruction of a printed function names it (the header admits no other form,
  `gate.rs#header_check`) and no operand of the machine reaches it. The pairing still refuses one (u3, 2026-12-05): the
  list is exactly the sites' distinct classes, so an unnamed table or a duplicate is `Rejected(Pairing)`.

  *Falsified by:* a `MeaningEnv` built outside `G::bm` whose program holds a `CallIndirect(t)` its `named` list lacks (the
  one production constructor takes `named` and `prog`'s code from one binding; the tests' envs carry no `CallIndirect`);
  an instruction form that nests code `visit_ins` does not enter (`seq_step`'s match is exhaustive and shares `visit_ins`);
  a table count past 2^n; or a mutant (an operand retargeted or wiped, a callee naming a table its caller does not) whose
  verdict or layer differs from the full arm's.

  *Measured* (the p1 spike, commit cad3ea5 on branch `spike-f-reach5`, one exe with the arm pruned and not, runs
  `2026-12-04-wf-*`, not on this branch): no verdict changed on 1173 replayed terms (the 103 over 2^23, 12 between 2^21
  and 2^23, the 1058), no test result changed, and none of 257 break cases (10 fixtures; each `call_indirect` retargeted,
  wiped or aimed, one at a time in each record, so a callee alone too; each `Call` retargeted; add to sub, constant plus
  one, `if` arms swapped) changed kind or layer. Work is 0.334 times on the 103 (all fit 2^23, 56 fit 2^22), 0.477 on the
  12 and 0.860 on the 1058; the quadratic coefficient falls from 254 to 11.8 per position squared. Not shown: ten small
  fixtures are no proof, and the replays ran on the spike's unshared reading, not this branch's gate.
  *Built* (Task 2b, 2026-12-04; `machine.rs#named_tables`, `MeaningEnv::named`, `G::bm` the one constructor): on this branch's
  stage-1 gate the first work count summed over the 60 census and shape rows falls from 7,482,676 to 7,070,114 (0.945; 21 rows
  move, none rises, the largest closure rows most: `depth_1_width_64` 962,413 to 678,942) and the second from 4,715,284 to
  4,685,946; verdicts equal (`verdicts_match`). The break attempts are `proof/tests/gate_reach.rs#call_indirect_mutants_keep_their_layers`
  (10 fixtures compile, 1 is `NotCovered` unmutated: a call cycle until classes), with per-fixture histograms equal before and after.
- **D2 Positions.** `compile.rs#Combinators` gives every lambda occurrence its own position: always unshare, which
  removes the cycle pre-check, the second build and a decision. Stage 2 measures it on the 1058 terms the gate Accepts
  now; if its bound is exceeded, fall back to a conditional second build (parked, trigger: that bound).
- **D3 Occurrences and sites.** A position is named by its owner's position and the lambda's ordinal in the owner's
  body; `pos_of` (today `Hash -> position`, first match, in `gate.rs#build`, `pairing`, `parse`, `callee_heads` and
  `widths.rs`) takes that pair. The gate's one walk numbers the positions (the entry first, then 0, 1, ..., each
  occurrence the next number) and the compiler reads them, so there is no second counter to agree with. A call site is
  named the same way (owner, ordinal of the call), the ordinal in emission (post-) order: a call's head, then each
  argument, then its `call_indirect` (a nested call's hop `j` right after argument `j`, an argument's own calls
  first). The gate pairs each `call_indirect`'s table (`frag.tables[t]`, in visit order) with its own site's class, not
  with the owner's union; the static-call half is a per-owner set comparison. The compiler's registry is checked
  against the gate's numbering, not trusted: a registry that differs from it is `Rejected(Pairing)` (`NotCovered` would
  let a swapped registry reach `jit.rs#kernel_verify`).
- **D4 One flow reading.** `gate/widths.rs` becomes `gate/reach.rs` (its tests `gate_reach.rs`, its type `Reach`);
  `closures` returns the classes, positions and calls; `compile.rs#build` calls it first (then `build_unchecked` with
  its positions) for the width rule, the nest flag and the tables it prints.
  `ir::Flow`, `Module::flow_widths_agree`, `Module::unary`'s use in `build` and the agreement test are deleted;
  `flow_probe_tests.rs#SHAPES` moves to the gate's tests with its expected answers asserted directly. The gate's
  reading is trusted, so the compiler may use it; the reverse is what the independence test forbids.
- **D5 Engine (e only).** `JitEngine::apply` answers a class-miss trap (wasmtime's indirect-call-to-null trap code) by
  the interpreter and counts it in `jit.rs#Stats`; other traps keep today's handling. Under e the flow pass is the
  compiler's (`ir::Flow` grown to per-site classes), a hint.

## End-state fit

- **Replaces:** `call_cycle`'s whole-width over-approximation (its edges follow classes; the check stays as the
  invariant); the by-width derivation of `dynamic_sets`; under f, `any_args`/`any_ret` and the compiler's flow pass.
- **Deletes:** under f, D4's list (stage 2); under e, `proof/gate/widths.rs` and the `Pointer` record rule instead.
  Either way, once stage 2 passes: RC1's model provers and `jit.rs#kernel_verify`, then RC2's scope API and
  `scripts/check/lemma_param_check.sh`. The fuzz guard above is rewritten: its "wrong arity reaches no proof" outcome
  was the cycle check declining a sound term, so it asserts agreement and a count of installs; under f a mutant table
  (a member dropped) must be `Rejected`, under e it must show installed then rerun in `stats` (reached only off the
  samples, like `OFF_SAMPLE` 777).
- **Adds:** table printing and the table list (about 40 lines, trusted, counted with the printer); under f the
  position on each seed, the fixpoint and the per-site read-out (a delta to `widths.rs`, renamed `reach.rs` at D4, trusted); under e the
  per-site class in `Flow` (untrusted), the occurrence count in the gate (about 30) and the rerun (about 20).
- **Parks (same commit as stage 1):** real recursion stays cyclic under every class; the conditional second build
  (D2); b; e, if f is built (trigger: terms f's unification cannot separate, counted at stage 2). Docs to fix when
  built: `docs/TOUR.md` (tables, the class reading), the comments that cite `flow_widths_agree`.

## Decision

**Where F2 comes from: f, decided 2026-12-03** (stage 0 met its bar). One trusted reading gives
width and class, `Accepted` keeps meaning every input, the compiler's flow pass and `any_args` go, and the engine is
untouched; its price is that the compiler's tables equal the gate's by construction, so no second reading sees a bug
in `widths.rs` or `shape.rs` (today the differential test does). **e** deletes the trusted check and makes a wrong
class cost time, at the price of `apply`'s contract; with f's reach at 746 of 746 it has no terms left to win.

## Stages and pass conditions

0. **Spike: f's reach. Done 2026-12-03** (Measured facts): the bar was Accepted at least the first prototype's and
   acyclic within a few terms of 746; it gave 435 and 643 Accepted and 746 acyclic.
1. **Tables, no narrowing.** Per-class tables with every class the width set; the table list moved to typed module
   data. Pass: `bash scripts/check/all.sh`, `proof/tests/baseline.rs#VERDICTS` unchanged, wasm bytes unchanged except
   the table declarations (goldens regenerated and diffed; the table cost is measured here), and a mutant table (a member
   dropped, two tables' members swapped, a `Pointer` record of another width added) is `Rejected(Pairing)`.
2. **Classes and unshared positions.** Pass: stage 0's counts on the real build; a module whose class edges close a
   cycle is declined, and a mutant that empties or drops a member of a non-empty table is `Rejected(Pairing)` (the
   controls stage 0 lacked); `twice`, `iterate` and `inconsistent_arity_*` stay compiled and `Accepted` (an empty class
   is an empty table); the compile fuzz and the over-application fuzz pass with the rewritten guard (the latter states
   its bound: a seed that does not compile is declined for the 100-table cap and for no other reason, at most 4 of 300,
   decided 2026-12-05); the 1058 Accepted
   terms keep their verdicts, no exception, with wasm and gate work within a bound set from stage 1's table measurement
   (1.2 times median is a guess to revise there).
3. **Delete** the provers and the scope API as their own plan (RC1, RC2), once the install census shows prover-only
   installs equal to the named residue, the over-budget terms. Retiring then sends them to the interpreter, and the
   fuzz's `universal_proof_count > 0` and `kernel_verified_count > 0` assertions change with it. **Done 2026-12-05**
   (`docs/superpowers/plans/2026-12-05-retire-model-provers.md`; "Stage 3 result" below).

Stage 1 result (2026-12-04): the table list is `CompiledFragment::tables`, `Ins::CallIndirect(t)` indexes it, the
`(type $tyW ..)` header lines are gone (an inline type use on each `call_indirect`). Table cost: the sum of
`wat::parse_str(..).len()` over the `golden_wat.rs` fixtures whose text changed (12 of them; the rest are byte-equal) is
1942 bytes at base and 1914 now; per fixture the change runs from down 15 (the type line went with no gain) to up 7 (a table with several
members, one `elem` each). Gate work: of the 60 census and shape
rows, 24 move and none rises but one by 1 (`c4`'s last count): the first work count falls by 4023 to 4196 on 18 rows (cause not
isolated: the gate does not read the wat text, so not the type line; inferred, the dispatch chain's tables and literals,
since closure rows carry the drop and `twice` moves by 2 in the check only), by 439 and 77 on two, and the second falls by at most 189 on six. The accepted column is
equal on every row and the verdicts are unchanged (`verdicts_match`).

Stage 2 result (2026-12-04, head cea145f; open points below): the census tsv of `2026-12-03-gatecov-census-fr` (2111 rows,
1806 distinct hashes) replayed by the base (stage 1 at d40f259, run `2026-12-04-cc-base21-2`, 2^21) and by stage 2 at 2^23
(`2026-12-04-cc-s2-replay23-2`); the 2^21 verdict is derived from the 2^23 row (its verdict where `work` is at most 2^21,
else `NotCovered`), compared by `docs/runs/2026-12-04/scripts/cc_compare.py` (output in the replay run's folder,
`compare.txt`). The derivation is checked: the census's first 20 rows at 2^21 (`cc-s2-first20-2`, all `Accepted`: 18 distinct
hashes agree) and 60 rows at the budget's edge, 30 over 2^21 and 30 just under (`cc-s2-edge21-2`; the hashes in `docs/runs/2026-12-04/edge21_hashes.txt`; the 30 under are the 30 largest work counts at or below 2^21, the 30 over a sample from 2101160 to 5473058): all 60 direct verdicts equal the derived
ones and the work counts of the 30 `Accepted` equal their 2^23 counts.
- The 1058 `Accepted` terms keep their `(verdict, reason)` at both budgets, no exception. The base replay has 1058
  `Accepted` and 748 `NotCovered` (746 call cycle, 2 work budget).
- Of the 746 call-cycle terms: none `Rejected`, none still call cycle; 560 `Accepted`
  at 2^21 (stage 0: 435), 742 at 2^23 (643); 182 over the 2^21 budget; **4 not compiled**, the 100-table cap (below). The 2
  work-budget terms of the base: both `Accepted` at 2^23, one still over 2^21 (the unit test's term).
- Cost over the 1058 at 2^21: gate work median per-term ratio 0.992 (ratio of medians 0.993, maximum 1.43, total 0.831),
  wasm bytes median 1.000 (ratio of medians 1.016, maximum 1.55, total 1.055); the 1.2 bound holds on both.
- The 4 not compiled are seeds of `over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs`
  (full hashes in `PARKED.md`, "The 100-table cap"): `lower` declines past `MAX_TABLES` = 100 (wasm's table limit), so
  `try_compile` is `None`. With the cap lifted in a throwaway tree (run `2026-12-04-cc-s2-cap4-2`) all four compile and read
  `NotCovered`, over the work budget at 2^21, and at the 2^23 replay budget all four read `Accepted` (run `2026-12-04-cc-s2-cap4-23-2`, work 5.6 to 6.6 M), so with the cap lifted the call-cycle reach is 746 of 746 as in p1's spike. The test's old `compiled_count == SEEDS` assertion failed at 296/300; it was the
  only failing test of the suite (`2026-12-04-cc-s2-suite`: 732 passed, 1 failed). **Decided 2026-12-05 (s1): the cap
  stays** (`PARKED.md`, "The 100-table cap": merging classes and one table per width with a guard are rejected) and the
  assertion is a stated bound: each seed that does not compile is `compile::Decline::TableCap` (`compile_specialised_why`
  names the furthest any attempt got), at most 4 of 300 (run `2026-12-05-s1-fuzz-debug3`).
- The compile fuzz's mutant table (2026-12-05, u2): in `a_branch_that_goes_wrong_off_the_samples_is_never_installed`, each
  of the 132 installed terms has a member dropped from a non-empty table of its fragment and the gate answers `Rejected`
  in all 132 (run `2026-12-05-u2-fuzz`); with the pairing's class check disabled the test fails (`2026-12-05-u2-tooth`).
  The table list is also exact since u3 (an unnamed table or a duplicate is `Rejected(Pairing)`).
- Install census (the same terms through `prove_install`, run `2026-12-04-cc-s2-census-2`): 1619 distinct `Accepted`, 182
  prover-only and 1 interpreted, all 183 over the work budget. The census condition of stage 3's trigger is met (`docs/superpowers/plans/2026-12-02-cleanup.md`, RC1); stage 2 itself was held for the cap decision, now made (above), so stage 3's trigger is the census condition alone.

Stage 3 result (2026-12-05, plan `docs/superpowers/plans/2026-12-05-retire-model-provers.md`): `prove_install` reads the gate's
verdict and nothing else (`Accepted` installs, `Rejected` counts as a verification failure, `NotCovered` runs interpreted); the
three model provers, their model, tests and bench are deleted, the `proof` module is the top-level `gate`, the kernel's scope
API and `Node::Free` are deleted, and `scripts/check/one_prover_check.sh` replaces `lemma_param_check.sh`. The 183 over-budget
terms now run interpreted (all `Accepted` at 2^23, run `2026-12-04-cc-s2-replay23-2`; the budget stays, a hotness-tiered
re-gate is parked in `PARKED.md`). End measurements: the whole workspace on the merged tree
(`cargo test --workspace -j 4 --no-fail-fast -- --test-threads 4`) gives 762 passed, 0 failed over 21 binaries (run
`2026-12-05-d1-merged-suite`, exit 0). Along the way: 760 over 19 binaries on the stage's own four `-p` flags (run
`2026-12-05-cc-s3-suite`; the 763 before `Node::Free` lost three tests: `free_matches_a_walk`, `a_free_is_rejected_everywhere`,
`a_term_with_a_free_never_checks`), then 761 once the review fix re-added `a_free_is_rejected_everywhere`'s asserts (run
`2026-12-05-cc-s3-t5-fix-suite`). `bash scripts/check/all.sh` prints `all: ok` (run `2026-12-05-cc-s3-t5-all2`). Demo and REPL
before and after: the `demo` binary and the REPL script, built at the base (run `2026-12-05-cc-s3-before2`) and at stage 3
(run `2026-12-05-cc-s3-after`), print identical "kernel-checked" lines (8 in the demo, 43 in the REPL; diffed 2026-12-05);
only the timing lines differ. Install census after stage 3 (run `2026-12-05-cc-s3-census`, `docs/superpowers/spikes/2026-12-05-install-census-after-stage3.patch`,
compared with `2026-12-04-cc-s2-census-2` by `docs/runs/2026-12-05/scripts/ic_compare.py`): exactly 182 terms lost their install,
all `NotCovered` "over the work budget of 2097152" now (181 had been installed by `prove_closure_expr`, 1 by
`prove_tail_recursive_universal`; 180 from the over-application fuzz), none for another reason, none gained; the 183rd over-budget
term was never installed.

## Open risks

- **One reading, no differential** (f): see Decision; `PARKED.md`, "Closures of more than one arity in one module",
  items 1 and 4, rest on differential tests that D4 removes. The shapes' asserted answers and the fuzz remain, and one
  independent check: a containment test (`crates/tatic/src/testing/closure_trace.rs`, run by
  `crates/tatic/src/gate/tests/closure_containment.rs`) runs the interpreter, in a tracer with its own tree and its own numbering of
  lambdas and call sites, and asserts that every closure call enters a lambda in its site's class. Its limits: it covers
  the corpus it is run on (the census rows, the gate's shapes, six hand-written flows, 400 seeds each of the compile
  fuzz's `gen_program` and `gen_redex_rich` generators, shared through `crates/tatic/src/testing/fuzz_gen.rs`, and the
  full 2111-term census replay, `#[ignore]`d), on a grid of integer arguments to a step bound, so a class too small
  only for a branch no grid argument takes, or past the bound, is not seen; and its numbering is cross-checked against the reading's by counts, widths, terms and
  occurrence order, so two same-width sites of one owner numbered in a swapped order would not be told apart.
  Results: 0 violations on 2111 census terms (5.15 M closure calls, runs `2026-12-05-t1-census`, `-census2`), and 0 on 403 of the 800 generated terms the reading accepts (1.08 M calls); with
  `Slots::solve`'s argument join deleted, the fixtures test fails (run `2026-12-05-t1-tooth3`).
- **Measured at stage 2** (above): unsharing's wasm size on the 1058 (1.016 times the median, 1.055 in total) and
  gate work (0.993 times the median); the over-budget terms are still D1a's.
- **Stage 0's suite** failed 15 tests: 4 mutant tests by a harness artifact (fixed in the patch, 16 of 16) and 11
  triaged since (Measured facts): no regression, and the tests that pin sharing or the width operand are rewritten in
  stage 2.

## Out of scope

The work budget (311 terms are over 2^21 and 103 over 2^23, none over 2^23 under D1a: a statement-size question, not a class one,
`docs/tier-cycle/`, "What gate work is made of once lambdas are unshared (g4, 2026-12-04)"; both budgets
are reported at every stage); curried-at-two-widths calls; capturing real recursion as a cycle-free class; changing
`well_typed`; the miner and the kernel's proofs.
