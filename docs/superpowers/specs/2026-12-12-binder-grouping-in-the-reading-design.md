---
status: draft
---

# Binder grouping in the reading

Item ID1 of `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`. How adjacent binders group into functions is a
property of how the module is read, not a rewrite of the term (decision n1, 2026-12-12, reopened below). The design is
the extended scan with number marks, built as the spike patches in `docs/runs/2026-12-13/patches/`: `k4-scan-hardened`,
`m3-kinds-in-the-reading`, `o5-worklist-solver`, in this order, on 91c20bbf, `peel_at` from `q4-free-indices-memo` (its
memo landed as `shape::free_indices` in d8f0cb7f; that hunk is dropped), and `s1-captures-from-the-reading` in
`docs/runs/2026-12-14/patches/`, after them. Measurements: `docs/tier-cycle/`, "The fold step (2026-12-11)", cited by
block title. Nothing here is built until the user approves it.

## Open questions for the user (each blocks the stage named; the Decisions block S2 on; recommendation first)

1. (S2) Split `gate/reach.rs`? It was 475 lines at d8f0cb7f; by the patches' line counts the patched file is about 980
   (not built; scaffolding included), under 1000 but thinly, so a choice. Recommend `gate/reach/scan.rs` for the scan
   and `UseCounts`.
2. (S2) Where `min(chain, args)` and the call-head dispatch of the reading and the scan live: in `classify`, with an
   under-applied `Rec` head read as `OtherCall` (recommended: one spelling for `reach`, `gate`, the builder and the scan,
   so the scan's second dispatch goes), or in each reader as the patches have it. Changing `classify` reruns the
   three-reference comparison (block "The number marks audited").
3. (S3) If the loss count fails: accept the loss (recommended if small), or keep the `I` curry as the fallback (it keeps
   `id`, `inserted`, `strip`, the `BetaV` half and the `I` decline).
4. (S1) Take captures by position into S1 (recommended: those sites change once), or into a stage after S2 (S1 is then
   the counts alone).

## Goals

- No identity is inserted, lifted, called or proved to group binders. Today `specialise.rs#curry` inserts `I = \z. z` per
  non-entry chain so that `shape.rs#peel` stops there: a lifted function and a call the gate proves (block "What a let
  costs the gate"; plan ID1; measured on the k4 tree). Met at S3: until then the `I` curry still runs.
- The grouping is read from the term by the one trusted reading (`gate/reach.rs#closures`). The compiler and the gate
  take each position's count and captures and each call's form from `Positions` and `Reach::nested`; neither decides one.
- A module that compiles uncurried and flat at d8f0cb7f keeps its module and its wat, except: where the marks refuse a
  typed term the reading does not follow (a dead branch behind a constant condition: 3 of 32,822 terms and 4 of about
  8900; block "The number marks audited, ..."); a call on a class with no lambda in a flat module, now read nested (none
  in the census; from the code, not built); and a `Rec` of two or more binders handed to a `Rec` head whose parameter a
  self call can rebind, which reads count 1, so the reading is `None` until the term is expanded (the one census term
  known to need it, `d2ddfdb1d7`, compiles without the curry on the k4 tree; block "The scan as one fixpoint, ...").
  Measured on spike trees only (block "The extended scan built"; the m3 run, 1870 probe rows).

## What the code does today (read at d8f0cb7f)

- `shape::peel` (over `peel_abs`, which counts every leading `Abs`) is called at seven sites outside `shape.rs`
  (`jit/compile.rs`: `Combinators::register`, `build_unchecked` twice; `gate.rs`: `captures`, `source_fn`, `width_check`;
  `gate/reach.rs#Slots::add`) and by `classify`. `Slots::add` takes captures from `shape::free_indices` (memoized by hash,
  charged against `WALK_STEPS`; tests in `gate/tests/reach_cost.rs`); `shape::free_vars` is still called by four
  production sites (`register`, three in `gate.rs`) and, in a test build, by `add` as an equality assert.
  `reach::closures` walks once; `Reach::nest` is module-wide (see End-state fit).

## Design

### The passes of the reading, in order

1. **Scan** (`Slots::scan`, `scan_args`, `scan_lambda`; syntax only). A *use node* is a lambda's parameter `k` or its
   result, keyed by the lambda's hash, valued in the flat lattice `TOP` (no use) > `n >= 2` > `1` by `UseCounts::meet`.
   A call of a parameter with `n` arguments gives its node `n`; any other use gives `1`. An argument of a literal head
   or of a self call depends on that head's parameter node, a body on its result node, a saturated call's value on its
   context; an over-applied call's result meets the arguments left over; a lambda used as a value meets `1` in all its
   nodes. What it does not follow reads `1`: the rest of a partly applied chain, the argument of an unknown head, a self
   call in the entry (untested). The scan matches `Term`, with a wildcard arm in its call-head dispatch: one more
   spelling of `classify`'s cases, without the self-call-first precedence (question 2 removes it). A missed case costs precision, not
   soundness, because `sites_agree` follows.
2. **Solve** (`UseCounts::solve`, o5): the greatest solution of `val[n] = meet(atom[n], val[d] for d in deps[n])` by a
   worklist over reverse edges, at most `3 * (nodes + edges)` steps. A cycle of passes-on keeps its atoms' meet.
3. **Walk** (`Slots::walk`). Each lambda occurrence is a position, numbered as today. A known call's head takes
   `min(chain, args)` parameters (a lambda; what is left of its chain is the lambda its body returns) or its whole chain
   (a `Rec`, which needs `args.len() >= chain`; an over-applied one is read). A closure value takes `resolve` of its use
   node (whole chain on `TOP`, `n` when `n` is in `2..=chain`, else 1); a value anywhere the scan does not reach takes
   1; a `Rec` value keeps its whole chain or the reading is `None`. A self call's arguments are read with the owner's own
   nodes (k4's fix of a term the first scan declined). The walk records `Positions::counts` (each position's count, the
   entry last), the grouped value slots (`Slots::marks`) and the number slots (`Slots::nums`).
4. **Fixpoint** (`Slots::solve(nest)`), after `closures` has chosen each call site's form: flat when its head's class,
   from the walk's joins, holds a grouped value, else nested, `(f a) b`. `Reach::nested` records the form of each
   closure call per owner in walk pre-order (a call before the calls of its arguments; a known over-application after
   its saturated part's arguments), not in the emission order of `sites`; the three readers must agree, so a test puts
   a call inside an argument of a call of the other form, and one inside an over-application `(. e) (f x y) z w`.
5. **Per-hop check** (`Slots::sites_agree`): every hop's argument count equals the arity of every closure in its head's
   class, else `None`; a class with no lambda passes at any width. It replaces `widths_agree` and is the one guard
   between the scan's counts and the reading, since the scan is outside the soundness induction in `reach.rs`.
   `kinds_agree` (Number marks) runs after it.

### Where the count lives and who reads it

`shape::peel_at(store, h, count)` is the one peel of a lambda occurrence: a `Rec` peels whole (`count` must be its
chain), a lambda takes its first `count` binders (q4's form, pinned by `peel_at_takes_the_first_binders`). Six of the
seven `peel` sites call it with `Positions::counts`; `Slots::add` takes the walk's own count and produces them.
`reach.rs` reads whole chains with `peel` and `peel_abs` (six call sites on the s1 tree: the scan's chain lookups,
`resolve`, the walk), so both stay crate-visible. S1's patch does not exist: it is cut from k4 (counts, `peel_at`) and s1
(captures).
`captures` draws its position first and `width_check` gains `&Positions`. In `gate.rs#parse` the `CombinatorCall` arm
checks the position's count against the term's. `gate.rs#Reading` carries `nested: &[bool]` and a form counter beside
the site counter; `compile.rs#call_unknown` nests by `Reach::nested`; tatic-wasm `Src::apply` reads one class as a flat
call and one class per argument as nested. `classify` is unchanged in the patches (question 2).

### Captures from the reading (s1; block "Captures from the reading, s1")

The reading is the one owner of a lambda's captures. `Slots::add` takes the list from `free_indices` (the body's free
indices past its binders and self binder, rebased) and `read` moves the lists to `Positions::caps` (by position, entry
last, as `counts`; a list depends on the term and its count there, not on the hash). The four production callers of
`free_vars` take it by position: `gate.rs#captures`, `source_fn`, `width_check` and `compile.rs#Combinators::register`
(through `Combinators::layout(pos)` and a `registered` flag set, which replace the `info` vector and its per-site list
clones). `free_vars` and `collect_free_vars` become `#[cfg(test)]`, the oracle of the assert in `Slots::add`: a
production caller fails to compile. Size about the same (gate.rs +20/-21, compile.rs +32/-32).

Trust. `reach.rs` imports nothing from `gate.rs` or `compile.rs`; `the_width_check_shares_no_code_with_the_builder`
passes; `closure_trace.rs` is untouched. The assert found the lists equal to `free_vars` in content and order at 50,546
lambda positions of the g1 probe; 18 were skipped (memo over 2000 nodes) and rest on code reading. A builder that lays
every list out reversed is `Rejected(Layer::Walk)` (`a_builder_that_lays_captures_out_in_another_order_than_the_reading_is_rejected`;
the verifier's variant rejected 5 of 16 hand terms, accepted none wrong). A reading that drops the last capture of a list
of two or more is declined, never accepted wrong; one hand term panicked under it and not without it (not investigated).
Not caught: a wrong list that keeps every needed variable, common to builder and gate. Production has one implementation,
`free_indices` (the more complex), where it had two compared only in test builds.

Measured on the s1 tree (91c20bbf and the patches, uncommitted; single runs, shared machine). `--lib`: 374 passed, 12
failed, the same 12 as without s1 (the d8f0cb7f baseline is not recorded). Census replay (1806 rows), both routes,
byte-identical; the probe's 1869 rows (1848 accepted, 1 `NotCovered`, 20 declined; the m3 run counted 1870 and 1849)
identical in every column. A chain of 5000 lambdas: `free_vars` visits 37,542,510 in compile and 112,657,555 in the gate
(three sites) to 0 (by construction); compile 33.8 s to 75-77 ms (test-only differential off). The gate answered
`NotCovered` (work budget 2097152) in both arms, in 120.7 s before and 2.7-4.5 s after, at d = 5000: the kernel cap bounds
both, so its speed on a chain it can finish is not shown. Unmeasured: `caps.iter().position` per read in `read_var`,
`build_read` and `Slots::var` is quadratic in a list's length (from the code). The s1 scaffolding (node counters,
`ORACLE_CHECKED`, `TATIC_S1_NODIFF`, the `gate4k` timing, the probe print) must not land; the patch still holds it.

### Number marks (m3)

The classes say which closures a slot can hold, not that it holds no number. `Slots::nums` holds the slots that hold a
number (a literal, an arithmetic result, each entry parameter: the engine calls the entry on `Int`s) or need one (an
operand, an `if` condition, the entry's result). `kinds_agree` returns `None` when the class of a mark holds a lambda's
birth. So, given the premise under Trust, a closure cannot reach an operand, a condition or the entry's result through
a call the per-hop check finds legal (a partial application is a call of one argument). Of the six crossed-width terms
(block "The six crossed-width terms through the gate, ..."), the reading refuses the three ill-typed ones that compute
wrong. The direct route accepts the two well typed ones and answers `NotCovered` for the other four; the pipeline route
also accepts the ill-typed one that is right after the specialiser rewrites it (block "A search for a well-typed
counterexample, ..."; without the marks the gate accepts the three wrong ones).

A call whose head's class holds a number and no lambda is left to the empty table's trap on purpose: refusing it moves
no probe row, fails 20 more tests and buys no soundness (block "The number marks audited, ..."; a PARKED `decided
against`). It depends on the marks refusing a class that mixes a number and a lambda.

### Cost

`WALK_STEPS` charges the scan, the solver, the walk and the fixpoint. The worklist solver (o5) is linear and reads 21800
levels where the pass solver stopped at 253 (block "The six crossed-width terms through the gate, and the solver's cost").

The memo is landed (d8f0cb7f; block "The memo and the hand tests landed", run 2026-12-14-r-t1-memo-chain16000-before):
a chain of 16000 nested lambdas cost 384,184,024 uncharged `free_vars` visits, now 48,014 steps. With captures by
position it is the only production implementation. Costs that hold:
- A chain whose lambdas capture everything (`capall`) is read at d = 100 (20,303 steps), declined at d = 400 to 4000;
  before, every depth (from the code). Charging captures is intended: the walk allocates their slots. No census row moved; `the_captures_a_chain_holds_are_charged_against_the_walk_budget` (d = 100, 1000) and
  `a_lambda_occurrence_is_charged_for_the_captures_it_holds` (an exact count) pin it.
- Steps: the spike tree (k4, o5, q4; 13 steps a level) reads a chain to 20,162 levels, the landed tree (3d+14 steps) to
  87,000 (t1 verifier: read at 87,000, `None` at 90,000). The compiler declines a tree over `MAX_TREE_NODES` (16,384) before any reading (finding),
  so a production chain is under 20,162 (inference).
- Still uncharged: `peel` per occurrence of a shared long chain; PARKED already holds it.

## What is left of the curry

`curry` becomes the expansion of `Rec`s alone (k4's `expand_recs` is `curry_with(.., with_id = false)`): `R e1 .. ek`,
`R` of n >= 2 binders, k = 0 (a bare value, never the entry) or k < n, becomes `(\x1 .. xn. R↑ x1 .. xn) e1 .. ek`,
the eta redex applied to the arguments, with its `Kind::Eta` trace (built 2026-12-13; chosen over the old expansion and
over none in the 2026-12-12 version of this file, "Second survey and the decisions of 2026-12-12"; the count in Checks
tests "none" again; plan ID1 records the landing). The patches only add the switch: `strip`, `inserted`, `id`, the
`BetaV` half of the trace, the base-holds-`I` decline and the `I` in `go`'s `Abs` arm and in `expand` go when it lands
(S3). It still runs after `specialise`, which would contract the expansion's beta redex. `compile_curried` is renamed
with it and keeps `compile_candidate`'s four attempts (specialised term, its expansion, base, its expansion); k4's hunk
that makes it call `expand_recs` lands in S3, so S2 keeps the `I` curry. A term it declines after S3 has no fallback
(Checks). S2 rewords `Decline::Outside`'s doc and the width comments of `lower_wat.rs`.

## Trust

The soundness argument is `reach.rs`'s induction on a run: a closure is born at a lambda, moves only along joins the
walk makes, and a call enters only members of its head's class. The oracle `testing/closure_trace.rs` (block "The scan
as one fixpoint, and a containment oracle that reads each site") compares counts and forms with it from its own runs.

- **Counts are outside the induction.** A count that does not fit a call with an unknown head fails `sites_agree`; a
  known head's count rests on the `want` check in `gate.rs#parse`. Support: the oracle found no containment or width
  violation over the census (block above; the earlier tree, rerun at S2, Checks). Mixed flat and nested modules rest
  on 3 hand modules and the generated-term searches (block "A search for a well-typed counterexample, ..."); nobody
  counted census modules with a flat and a nested call side by side (Checks). Not proved.
- **The marks rest on one premise**: every flow of a value is a join the walk makes, so a slot whose class has no lambda
  holds no closure. Audited, not proved (block "The number marks audited, ..."): 128 hand terms and random terms with
  `Rec`, none accepted and wrong; with the check off, 86 routes of the table of 128 terms (two routes each) and 1840
  terms of seed 1 are wrong. The random terms have entry and fragment arity 1, and 59% are declined by the compiler.
  Changed-arity fragments (same block): none accepted wrong, though most ill-typed ones agree only because both sides
  fail.
- **The type check is unchanged** (`jit.rs#try_install`: arity, `typing::well_typed`, sample verify, gate). With the
  marks on, removing it and the verify's verdict installs ill-typed fragments, almost all agreeing only by both
  failing, none differing from the interpreter: from random terms without `Rec` (block "The engine without the type
  check, ..."; arity-1, finite grids) and from 120,000 untyped `Rec` terms (block "The untyped `Rec` fuzz through the
  engine, t3": 9,534 installed, 0 differ, 6,987 by both failing; marks off 23,846 installed, 12,389 differ). Only 721
  fragments (20 direct) agree on a value after a `Rec` ran in compiled code; the marks-on arm has no planted-fault
  control; the run's `BadTrace` finding is on the spike's curry, unchecked on the landed one. An inference.
- **A shared `shape.rs` fault** (three independent references agree with `shape.rs` on every subterm compared; a
  separate run of 17 planted faults shows what the gate sees; block "The number marks audited, ..."). Captures: see
  Captures. A shared fault in `classify`, `match_self_call` or `peel` is not seen by the gate alone: `try_compile`'s
  translation validation or `ir::check` stops each.
- **A builder that groups otherwise than the reading** changes the occurrence list or a record's width, so the registry
  comparison or `width_check` fails: `Rejected` (argued from the code). Past `WALK_STEPS` the reading is `None`. The
  open entry is refused since f01d9d57; the marks assume it.

## Decisions

Proposed 2026-12-14, awaiting the user's confirmation (PARKED and plan ID1 still say "mode of the module"): grouping is
the extended scan with number marks. Searched: nothing removed; no surveyed project uses it (inference: none in the
2026-12-12 survey). Cost: `reach.rs` 475 lines (d8f0cb7f) to about 980 (question 1), one audited premise, a flat-call
benefit measured on six synthetic loops (block "What a flat closure call is worth"). Rivals: plan ID1 (D1) and the
2026-12-12 version (`git show d8f0cb7f:docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`; run
2026-12-12-e1-scan6), and the scan without marks (the gate accepts three wrong ill-typed crossed-width terms; only the
type check keeps them out).

## End-state fit

| Change | Where it lands | Replaces | Deletes |
|---|---|---|---|
| Count per position | `shape.rs#peel_at`, `Positions::counts`; `peel` and `peel_abs` stay for `reach.rs`'s whole-chain reads | `shape::peel` at 7 sites | none; no guard for `peel` (Checks) |
| Captures by position | `reach.rs#Positions::caps`; `gate.rs#captures`, `source_fn`, `width_check`, `Combinators::layout` read it | `free_vars` at 4 production sites; the `info` list clones, `Combinators.store`, `width_check`'s `store` | `free_vars` and `collect_free_vars` go `cfg(test)`: a production caller no longer compiles, so no text guard |
| Scan, worklist, `leaf_chain` (`body_scan`, `Slots::marks` are fields) | `gate/reach/scan.rs` (question 1) | module `nest` | `Reach::nest` |
| Per-site forms | `Reach::nested`, `gate.rs#Reading`, `call_unknown`, tatic-wasm `Src::apply` | the `nest` flags (`Reach::nest`, `Reading.nest`, `Src::apply`'s parameter) | `nest_calls`, the flags |
| Per-hop and kind checks | `reach.rs#Slots::sites_agree`, `nums`, `kinds_agree` | `widths_agree` | `widths_agree` |
| Tests, comments, tour | `reach/tests.rs`; the oracle (`closure_trace.rs`, `closure_containment.rs`: its module `nest` goes); `Reach::unary`'s five call sites re-derived; `Decline::Outside` and `lower_wat.rs` comments; tour entries per stage (Landing) | the tests pinning old declines (to be listed with the plan) | none |
| Expansion alone | `specialise.rs#expand_recs`, `compile_curried` renamed with its test callers | `curry` | `id`, `inserted`, `strip`, `BetaV` half, `I` decline |

## Landing

Rebase each patch onto d8f0cb7f. It added the open-entry line to `gate/reach.rs#read` (keep it after the patches'
`fl.add(entry, None)`), `an_open_entry_is_not_read` and a forged-open-entry test to `gate_reach.rs` (k4, m3 and o5
append there), and `free_indices` with `Slots::fv` (q4's hunks for them are dropped; `Slots::add(h)` gains the count). The
plan's task lists (tests to re-derive, mutants per trusted part, what must not land) are written with the plan. Each stage
updates the docs it makes stale:

- S1: `peel_at`, `Positions::counts` with every count the whole chain, `Positions::caps` and the four sites reading it,
  `free_vars` `cfg(test)`; neutral: replay, probe, goldens and `gate_work_census.txt` byte-identical (the s1 tree showed
  the first two; rerun here). Deletes PARKED's "Quadratic uncharged `free_vars` walks" entry; fixes the tour's `free_vars`
  wording (line 26).
- S2: scan, worklist, per-site forms, `sites_agree`, the marks (m3), builder, gate, `Src::apply` and the oracle
  (containment goes unchecked without it), as one change with no tip between its commits: without the marks the gate
  accepts the three wrong crossed-width terms. `gate/tests/gate_reach.rs` (922 lines at d8f0cb7f, limit
  1000; the patches took it from 870 to 1472, so about 1524 here; the ignored harnesses stay patches) splits at the
  `SHAPES` table in the same commit. Gate-alone tests of fragments the marks
  refuse, and `KINDS_OFF`, take a `cfg(test)` parameter of `closures`, not the spike's thread-local. The tour entries
  naming `Reach::nest` and non-unary closures change here (CLAUDE.md's tour rule), and PARKED's and plan ID1's "mode of
  the module" lines. Goldens and work move; each diff read once, after the marks. Four trusted parts have no test that
  fails when they are dropped (k4's report): the scan's second dispatch, the `If` context, `resolve`'s `Rec` rule, the
  entry-`Rec` case; S2 adds them. `mod tests;` goes at the end of `reach.rs` (k4 puts it at line 108, where
  `testing/independence.rs#assert_independent` stops checking, so `the_width_check_shares_no_code_with_the_builder` passed
  vacuously); the test asserts its region contains `fn closures`, and names `reach/scan.rs` if question 1 splits it. `k3_crossed_terms_through_the_gate` asserts the two well typed accepted and the three wrong
  refused.
- S3: k4's switch of `compile_curried` to `expand_recs` and the deletions, after the loss count (Checks). The tour
  entries for `specialise.rs#curry` and `compile_curried` (and the data flow's step 5) change with it (`tour_check.sh`
  fails on renamed cites); it moves the goldens of terms that compile through an `I`. Also `proven.md` ("A curried term
  is typable whenever its base is"), the comment sweeps and the 2026-11-17 curried-rows-as-unary spec.
- No flag, env var (`TATIC_M3`), thread-local (`PHASE_STEPS`), counter, `#[ignore]` harness or switch of the spikes lands
  (each stage greps `gate/reach.rs`, `gate.rs`, `jit/shape.rs`, `jit/compile.rs` for them). A seeded slice of the m3 fuzz
  lands as an ordinary test; the full harnesses stay patches.

## Checks

- Answers identical over corpus and census (compiled against interpreter, both routes). For terms that compile uncurried
  and flat at d8f0cb7f, wat byte-identical after S2 against a d8f0cb7f worktree build saved as a run record, the
  marks' refusals, the `Rec`-value terms and calls on lambda-less classes (Goals) listed as expected differences. The
  oracle's census replay rerun on the final tree, gating: no containment or width violation.
- Tables per module (`lower_wat::MAX_TABLES` = 100, a module over it is `TableCap`, which `compile_fuzz.rs` pins at 0)
  counted over census, corpus and `compile_fuzz` on the spike tree before the plan (the number goes into this spec; the
  per-module maximum was never counted) and on the S2 tree, against d8f0cb7f; a module newly over it is declined as at
  the cap today: a loss for PARKED, or S2 stops for the user's choice. Tables are one per distinct `{width, members}`
  class (`lower_wat.rs#table_of`): a nested call of n arguments uses up to n (hops on empty classes share one), a flat
  call used one.
- Census modules with a flat and a nested call side by side, counted on the spike tree before S2: if none, per-site forms
  serve only 3 hand modules and generated terms, and a module-wide flag is the rival to test.
- Before S3, on a throwaway worktree of the S2 tree with three arms (the `I` curry, expansion alone, no curry; a run
  record): terms that compile in one arm and are declined in another, over the typed generators, the corpus and the
  census, counted, `Rec` values among them (Goals). A class holding two counts compiled through the `I` before and has
  no fallback after. Pass: none lost in corpus and census, every other loss listed with a PARKED entry; else question 3.
  If no term needs the expansion, `expand_recs`, `Kind::Eta`, `compile_curried` and its expanded attempts go too
  (`compile_candidate` keeps two), and the `Rec` terms read `None`, declined.
- Gate tests: a module built with another grouping than the reading's is `Rejected`; a nested and a flat site of two or
  more arguments in one module is `Accepted`; of the six crossed-width terms the gate accepts the two well typed.
- `free_vars` `cfg(test)` (S1) is compiler-guarded. `peel` is not (`reach.rs` keeps whole-chain reads), and no text guard
  is written for it. Other new trusted code is covered by the tests of S2, not by a script.

## Parked on landing

Entries written in the commit that leaves each, with trigger: nodes keyed by hash (precision only); a self call in the
entry (untested); the marks' over-refusals and the `Rec`-value declines; rerun of the m3 fuzz and the oracle on a change
to `shape.rs`; the panic of `rec:k0_base_identity` under a dropped last capture (not investigated); the quadratic
`caps.iter().position` (unmeasured); the 18 positions past the 2000-node assert. `decided against`: refusing a
number-called head (Number marks).
