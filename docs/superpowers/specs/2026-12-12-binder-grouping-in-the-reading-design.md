---
status: done
---

# Binder grouping in the reading

Item ID1 of `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`. How adjacent binders group into functions is a
property of how the module is read, not a rewrite of the term (decision n1, 2026-12-12, reopened below). The design is
the extended scan with number marks, built as the spike patches in `docs/runs/2026-12-13/patches/`: `k4-scan-hardened`,
`m3-kinds-in-the-reading`, `o5-worklist-solver`, in this order, on 91c20bbf, `peel_at` from `q4-free-indices-memo` (its
memo landed as `shape::free_indices` in d8f0cb7f; that hunk is dropped), and `s1-captures-from-the-reading` in
`docs/runs/2026-12-14/patches/`, after them. Measurements: `docs/tier-cycle/`, "The fold step (2026-12-11)", cited by
block title. Approved by the user 2026-12-14 (with u1, Decisions). S1 and S2 are built (2026-12-15), and S3 (2026-12-16, on the user's go after its entry gates: Checks, "Before S3"
and "S3 as built"): the three "Landed as" paragraphs of that section.

## Goals

- No identity is inserted, lifted, called or proved to group binders. Until S3 the curry of `jit/specialise.rs` inserted `I = \z. z` per
  non-entry chain so that `shape.rs#peel` stopped there: a lifted function and a call the gate proved (block "What a let
  costs the gate"; plan ID1; measured on the k4 tree). Met at S3 (2026-12-16): the rewrite left is
  `specialise.rs#expand_recs`.
- The grouping is read from the term by the one trusted reading (`gate/reach.rs#closures`). The compiler and the gate
  take each position's count and captures and each call's form from `Positions` and `Reach::nested`; neither decides one.
- A module that compiles uncurried and flat at d8f0cb7f keeps its module and its wat, except: where the marks refuse a
  typed term the reading does not follow (a dead branch behind a constant condition: 3 of 32,822 terms and 4 of about
  8900; blocks "The number marks audited, ..." and "A search for a well-typed counterexample, ..."); a call on a class
  with no lambda in a flat module, now read nested (none in the census: its flat modules keep their text, Checks); a
  lambda of two or more binders handed to a let-bound function, a head the scan does not know, which reads one
  parameter, so its call nests where it was flat (four hand rows of the probe's direct route and no census row;
  accepted by the user 2026-12-15, `PARKED.md`, "A lambda handed to a let-bound function reads one parameter"); a `Rec` of two or
  more binders handed to a `Rec` head whose parameter a self call can rebind, which reads count 1, so the reading is
  `None` until the term is expanded (no census term has the shape: `d2ddfdb1d7`, named here until 2026-12-16 as the
  one, is read as written and `Accepted` in `2026-12-15-grouping-s2-probe`); and the accepted losses of S3's count. Gate work and verdicts are unchanged on spike trees (block "The extended scan
  built"; the m3 run, 1870 probe rows); wat identity is the S2 check.

## What the code does today (read at d8f0cb7f)

Terms (class, hop, join, birth, `Positions`) are defined in the header comment of `gate/reach.rs` and `docs/TOUR.md`.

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
   spelling of `classify`'s cases, without the self-call-first precedence; u1 (Decisions) moves it into `classify`. A missed case costs precision, not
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
4. **Fixpoint** (`Slots::solve`, per-site forms `nest: &[bool]` in the patch), after `closures` has chosen each call site's form: flat when its head's class,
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
chain), a lambda takes its first `count` binders (q4's form, pinned by `peel_at_takes_the_first_binders`). Three of the
seven `peel` sites call it with `Positions::counts` (`source_fn`, `build_unchecked` twice); three read count and
captures from `Positions` and peel nothing; `Slots::add` produces them: at S1 it takes the whole chain from
`peel_abs`, from S2 the walk's own count. `reach.rs` reads whole chains with `peel` and `peel_abs` (eight call sites on
the s1 tree: the scan's chain lookups, `resolve`, the walk), so both stay crate-visible. The patches for S1 and S2 do not
exist: S1 is cut from k4 (counts, `peel_at`) and s1 (captures); S2 is k4, m3 and o5 minus S1's hunks, the hunk list
produced with the plan.
`captures` draws its position first and `width_check` gains `&Positions`. In `gate.rs#parse` the `CombinatorCall` arm
checks the position's count against the term's. `gate.rs#Reading` carries `nested: &[bool]` and a form counter beside
the site counter; `compile.rs#call_unknown` nests by `Reach::nested`; tatic-wasm `Src::apply` reads one class as a flat
call and one class per argument as nested. `classify` is unchanged in the patches; u1 (Decisions) changes it.

### Captures from the reading (s1; block "Captures from the reading, s1")

The reading is the one owner of a lambda's captures. `Slots::add` takes the list from `free_indices` (the body's free
indices past its binders and self binder, rebased) and `read` moves the lists to `Positions::caps` (by position, entry
last, as `counts`; a list depends on the term and its count there, not on the hash). The four production callers of
`free_vars` take it by position: `gate.rs#captures`, `source_fn`, `width_check` and `compile.rs#Combinators::register`
(through `Combinators::layout(pos)` and a `registered` flag set, which replace the `info` vector and its per-site list
clones). `free_vars` and `collect_free_vars` become `#[cfg(test)]`, the oracle of the assert in `Slots::add`: a
production caller fails to compile.

Trust. `reach.rs` imports nothing from `gate.rs` or `compile.rs`; `the_width_check_shares_no_code_with_the_builder`
passes; `closure_trace.rs` is untouched. The assert found the lists equal to `free_vars` in content and order at 50,546
lambda positions of the g1 probe; 18 were skipped (memo over 2000 nodes) and rest on code reading. A builder that lays
every list out reversed is `Rejected(Layer::Walk)` (`a_builder_that_lays_captures_out_in_another_order_than_the_reading_is_rejected`). A
reading that drops the last capture of a list of two or more is declined, never accepted wrong (one panic: Parked).
Not caught: a wrong list that keeps every needed variable, common to builder and gate.

Measured on the full s1 tree (91c20bbf and all patches, uncommitted; single runs, shared machine; block "Captures from
the reading, s1"), not on S1's tree, so S1 retakes the replay, the probe and the 50,546-position assert count: census
replay (1806 rows), both routes, byte-identical; the probe's 1869 rows identical in every column; a chain of 5000
lambdas compiles in 75-77 ms where it took 33.8 s. The gate answered `NotCovered` at the work budget in both arms, so
its speed on a chain it can finish is not shown. The s1 scaffolding
(node counters, `ORACLE_CHECKED`, `TATIC_S1_NODIFF`, the `gate4k` timing, the probe print) must not land.

### Number marks (m3)

The classes say which closures a slot can hold, not that it holds no number. `Slots::nums` holds the slots that hold a
number (a literal, an arithmetic result, each entry parameter: the engine calls the entry on `Int`s) or need one (an
operand, an `if` condition, the entry's result). `kinds_agree` returns `None` when the class of a mark holds a lambda's
birth. So, given the premise under Trust, a closure cannot reach an operand, a condition or the entry's result through
a call the per-hop check finds legal (a partial application is a call of one argument). Of the six crossed-width terms
(block "The six crossed-width terms through the gate, ..."), the reading refuses the three ill-typed ones that compute
wrong. The direct route accepts the two well typed ones and answers `NotCovered` for the other four; the pipeline route
also accepts the ill-typed one that is right after the specialiser rewrites it (block "A search for a well-typed
counterexample, ...").

A call whose head's class holds a number and no lambda is left to the empty table's trap on purpose: refusing it moves
no probe row, fails 20 more tests and buys no soundness (block "The number marks audited, ..."; a PARKED `decided
against`). It depends on the marks refusing a class that mixes a number and a lambda.

### Cost

`WALK_STEPS` charges the scan, the solver, the walk and the fixpoint. The worklist solver (o5) is linear and reads 21800
levels where the pass solver stopped at 253 (block "The number marks audited, changed-arity fragments run, number-called
heads, and a worklist solver").

The memo is landed (d8f0cb7f; block "The memo and the hand tests landed", run 2026-12-14-r-t1-memo-chain16000-before):
a chain of 16000 nested lambdas cost 384,184,024 uncharged `free_vars` visits, now 48,014 steps. With captures by
position it is the only production implementation. Costs that hold:
- A chain whose lambdas capture everything (`capall`) is read at d = 100 (20,303 steps), declined at d = 400 to 4000;
  before, every depth (from the code). Charging captures is intended: the walk allocates their slots. No census row
  moved; `the_captures_a_chain_holds_are_charged_against_the_walk_budget` pins it.
- Steps: 3d+14 for a chain of d levels on the landed tree (same block). The compiler declines a tree
  over `MAX_TREE_NODES` (16,384) before any reading, so a production chain is at most about 5,460 levels (finding).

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
  known head's count is `shape::classify`'s (u1), which `gate.rs#parse` compares with the reading's. Support: the oracle found no containment or width
  violation over the census (block above; the earlier tree, rerun at S2, Checks). Mixed flat and nested modules rest
  on 5 hand modules and the generated-term searches (block "A search for a well-typed counterexample, ..."); census
  modules with a flat and a nested call side by side were counted on the spike tree (none: Checks), not on the
  built tree. Not proved.
- **The marks rest on one premise**: every flow of a value is a join the walk makes, so a slot whose class has no lambda
  holds no closure. Audited, not proved (block "The number marks audited, ..."): 128 hand terms and random terms with
  `Rec`, none accepted and wrong; with the check off, 86 routes of the table of 128 terms (two routes each) and 1840
  terms of seed 1 are wrong. The random terms have arity 1; the compiler declines 59%.
  Changed-arity fragments (same block): none accepted wrong.
- **The type check is unchanged** (`jit.rs#try_install`: arity, `typing::well_typed`, sample verify, gate). With the
  marks on, removing it and the verify's verdict installs ill-typed fragments, almost all agreeing only by both
  failing, none differing from the interpreter: from random terms without `Rec` (block "The engine without the type
  check, ..."; arity-1, finite grids) and from 120,000 untyped `Rec` terms (block "The untyped `Rec` fuzz through the
  engine, t3": 9,534 installed, 0 differ, 6,987 by both failing; marks off 23,846 installed, 12,389 differ). Only 721
  fragments (20 direct) agree on a value after a `Rec` ran in compiled code; the marks-on arm has no planted-fault
  control; the run's `BadTrace` finding (4,545 of 120,000 compiles) is on `expand_recs` (the landed `expand` had the first of its two kinds, fixed 2026-12-15: Checks, "Before S3").
- **A shared `shape.rs` fault** (three independent references agree with `shape.rs` on every subterm compared; a
  separate run of 17 planted faults shows what the gate sees; block "The engine without the type check, an open entry
  refused, `shape.rs` audited, ..."). Captures: see
  "Captures from the reading". A shared fault in `classify`, `match_self_call` or `peel` is not seen by the gate alone: `try_compile`'s
  translation validation or `ir::check` stops each.
- **A builder that groups otherwise than the reading** changes the occurrence list or a record's width, so the registry
  comparison or `width_check` fails: `Rejected` (argued from the code). Past `WALK_STEPS` the reading is `None`. The
  open entry is refused since f01d9d57; the marks assume it.

## Decisions

Confirmed by the user 2026-12-14 (PARKED and plan ID1 said "mode of the module" until S2 landed): grouping is
the extended scan with number marks, captures from the reading. Searched: nothing removed; no surveyed project uses it (inference: none in the
2026-12-12 survey). Rivals: plan ID1 (D1), and the scan without marks (the gate accepts three wrong ill-typed
crossed-width terms; only the type check keeps them out: it drops `nums`, `kinds_agree` and their audits, at the cost
of a gate that is sound only on well-typed terms).

u1, 2026-12-14: `min(chain, args)` and the call-head dispatch of the reading and the scan live once in
`jit/shape.rs#classify`, with an under-applied `Rec` head read as `OtherCall`; the scan's second dispatch goes. S2 adds
the `classify` edit as its own commit, with the three-reference rerun (block "The engine without the type check, ...")
and its listed wat differences; `classify` keeps `peel` of the whole chain. Rival: each reader keeps its own copy, as
the patches have it (three spellings that must agree by hand).

## End-state fit

| Change | Where it lands | Replaces | Deletes |
|---|---|---|---|
| Count per position | `shape.rs#peel_at`, `Positions::counts`; `peel` and `peel_abs` stay for `reach.rs`'s whole-chain reads | `shape::peel` at 7 sites | none; no guard for `peel` (Checks) |
| Captures by position | `reach.rs#Positions::caps`; `gate.rs#captures`, `source_fn`, `width_check`, `Combinators::layout` read it | `free_vars` at 4 production sites; the `info` list clones, `Combinators.store`, `width_check`'s `store` | `free_vars` and `collect_free_vars` go `cfg(test)`: a production caller no longer compiles, so no text guard |
| Scan, worklist, `leaf_chain` (`body_scan`, `Slots::marks` are fields) | `gate/reach.rs` and `gate/reach/scan.rs` (624 and 278 lines as landed; the scan is a child module from the start) | module `nest` | `Reach::nest` |
| Per-site forms | `Reach::nested`, `gate.rs#Reading`, `call_unknown`, tatic-wasm `Src::apply` | the `nest` flags (`Reach::nest`, `Reading.nest`, `Src::apply`'s parameter) | `nest_calls`, the flags |
| Per-hop and kind checks | `reach.rs#Slots::sites_agree`, `nums`, `kinds_agree` | `widths_agree` | `widths_agree` |
| Tests, comments, tour | `reach/tests.rs`; the oracle (`closure_trace.rs`, `closure_trace.rs`: `Tracer.nest` goes); `Reach::unary`'s five call sites re-derived; `Decline::Outside` and `lower_wat.rs` comments; tour entries per stage (Landing) | the tests pinning old declines (to be listed with the plan) | none |
| Expansion alone (S3, if the loss count passes) | `specialise.rs#expand_recs`, `compile_curried` renamed with its test callers | `curry` | `id`, `inserted`, `strip`, `BetaV` half, `I` decline |
| `classify` (u1) | `jit/shape.rs#classify` takes `min(chain, args)` and the call-head dispatch | the scan's second dispatch | none |

## Landing

S1 and S2 landed 2026-12-15 and S3 2026-12-16 as written below; the bullets keep the plan's tense as its record, and what the landing
found is in Checks ("S2 as built", "S3 as built") and the finding's three "Landed as" paragraphs.

Rebase each patch onto d8f0cb7f. f01d9d57 added the open-entry line to `gate/reach.rs#read` (keep it after the patches'
`fl.add(entry, None)`) and `an_open_entry_is_not_read`; d8f0cb7f added a forged-open-entry test to `gate_reach.rs` (k4,
m3 and o5 append there), and `free_indices` with `Slots::fv` (q4's hunks for them are dropped; `Slots::add(h)` gains
the count). The
plan's task lists (tests to re-derive, mutants per trusted part, what must not land) are written with the plan. Each stage
updates the docs it makes stale:

- S1: `peel_at`, `Positions::counts` with every count the whole chain, `Positions::caps` and the four sites reading it,
  `free_vars` `cfg(test)`; neutral: replay, probe, goldens and `gate_work_census.txt` byte-identical (the s1 tree showed
  the first two; rerun here). Deletes PARKED's "Quadratic uncharged `free_vars` walks" entry; fixes the tour's `free_vars`
  wording (line 26).
- S2: scan, worklist, per-site forms, `sites_agree`, the marks (m3), builder, gate, `Src::apply` and the oracle
  (containment goes unchecked without it), as one change with no tip between its commits: without the marks the gate
  accepts the three wrong crossed-width terms. `gate/tests/gate_reach.rs` (922 lines at d8f0cb7f, limit
  1000; the patches add about 600 lines, 825 to 1446 on 91c20bbf measured, so about 1525 here, derived; the ignored
  harnesses stay patches) splits at the `SHAPES` table in the same commit. Gate-alone tests of fragments the marks
  refuse, and `KINDS_OFF`, take a `cfg(test)` parameter of `closures`, not the spike's thread-local. The tour entries
  naming `Reach::nest` and non-unary closures change here (CLAUDE.md's tour rule), and PARKED's and plan ID1's "mode of
  the module" lines. Goldens and work move; each diff read once, after the marks. Entry gates, counted before S2 and
  kept as run records: tables per module, census modules with a flat and a nested call side by side (Checks) and the
  d8f0cb7f wat baseline; a failed count stops S2 for the user's choice. Three trusted parts have no test that fails when
  they are dropped (found by reading k4's tests, not by mutation; the six mutants k4-mut1 to -mut6 each fail a test):
  the `If` context, `resolve`'s `Rec` rule, the entry-`Rec`
  case; S2 adds them (PARKED gets the three if S2 does not land). `mod tests;` goes at the end of `reach.rs` (k4 puts it at line 108, where
  `testing/independence.rs#assert_independent` stops checking, so `the_width_check_shares_no_code_with_the_builder` passed
  vacuously); the test asserts its region contains `fn closures`.
- S3: k4's switch of `compile_curried` to `expand_recs` and the deletions, after the loss count and the `BadTrace`
  check (Checks; both done 2026-12-15); expansion alone lands, and a follow-up deletes it if the count finds no term needing it. The tour entries for `specialise.rs#curry` and `compile_curried` (and the data flow's step 5) change with it (`tour_check.sh`
  fails on renamed cites); it moves the goldens of terms that compile through an `I`. Also `proven.md` ("A curried term
  is typable whenever its base is"), the comment sweeps and the 2026-11-17 curried-rows-as-unary spec.
- No flag, env var (`TATIC_M3`), thread-local (`PHASE_STEPS`), counter, `#[ignore]` harness or switch of the spikes lands
  (each stage greps `crates/tatic/src` for `TATIC_`, `ORACLE_`, `PHASE_STEPS`, `FV_NODES`, `FI_NODES`, `KINDS_OFF`). A seeded slice of the m3 fuzz
  lands as an ordinary test; the full harnesses stay patches.

## Checks

- Answers identical over corpus and census (compiled against interpreter, both routes). For terms that compile uncurried
  and flat at d8f0cb7f, wat byte-identical after S2 against a d8f0cb7f worktree build saved as a run record, the
  marks' refusals, the `Rec`-value terms and calls on lambda-less classes (Goals) listed as expected differences. The
  oracle's census replay rerun after S2 and again after S3, gating: no containment or width violation.
- Tables per module (`lower_wat::MAX_TABLES` = 100, a module over it is `TableCap`, which `compile_fuzz.rs` pins at 0)
  counted over census, corpus and `compile_fuzz` on the spike tree before S2 (the number goes into this spec; the
  per-module maximum was never counted) and on the S2 tree, against d8f0cb7f; a module newly over it is declined as at
  the cap today, and S2 stops for the user's choice (as in Landing). Tables are one per distinct `{width, members}`
  class (`lower_wat.rs#table_of`): a nested call of n arguments uses up to n (hops on empty classes share one), a flat
  call used one. Counted 2026-12-15 (plan Task 5), the most tables in one module, d8f0cb7f then the spike tree
  (91c20bbf with k4, m3, o5, q4, s1): the probe (census through the pipeline, `SHAPES`, the `Rec` expansions, hand
  terms, corpus, 1954 rows) 28 then 10 (`2026-12-15-grouping-b0-probe2`, `2026-12-15-grouping-gate-spike`); the census
  replay through the pipeline 28 then 10 (`2026-12-14-grouping-b0-pipe`, `2026-12-15-grouping-gate-pipe`); the plain
  census replay 98 then 98, the three largest 95, 96 and 98 on both (`2026-12-14-grouping-b0-plain`,
  `2026-12-15-grouping-gate-plain`); `compile_fuzz` 28 then 10 (`2026-12-15-grouping-b0-fuzz`, 943 compiled terms;
  `2026-12-15-grouping-gate-fuzz`, 919). No module is over 100 on either tree. On the spike tree `compile_fuzz` fails one
  test, `a_branch_that_goes_wrong_off_the_samples_is_never_installed`: its "closure as Int" terms (29, 32 and 41 in its
  three hosts) are no longer compiled, where the type check refused them before, so its assert that each kind reaches
  the ill-typed outcome is a pin S2 re-derives.
- Census modules with a flat and a nested call side by side, counted on the spike tree before S2 (the earlier scan found
  none): if none, per-site forms serve only 3 hand modules and generated terms, and a module-wide flag is the rival.
  Counted 2026-12-15 (plan Task 5, run `2026-12-15-grouping-gate-spike`, each module's closure calls by form and
  argument count from the reading): of the 1806 census modules none has a flat call and a nested call of two or more
  arguments each; 384 have a flat call of two or more arguments, 2 a nested one, and 251 have a flat call of two or
  more arguments beside a nested call of one argument (which is the same call either way). Outside the census the
  probe's hand rows have 5 such modules, all compiled without the specialiser (the `g1:d:` rows of `i2`/`i3`
  `h3-arity-conflict` and `h5-pass-through-and-hand-back`, `i3` `m1`, `m3`, `m4`). Against the baseline probe no row
  that installed stops installing (the baseline's 1914 all install, and 10 more do: 1924); 21 rows the baseline compiled and did not install are declined (20 of `SHAPES`,
  one hand term), and the rows that go through the curry fall from 292 to 15. With these counts the user chose per-site
  forms over the module-wide flag (2026-12-15).
- Before S3, on a throwaway worktree of the S2 tree with three arms (the `I` curry, expansion alone, no curry; a run
  record): terms that compile in one arm and are declined in another, over the typed generators, the corpus and the
  census, counted, `Rec` values among them (Goals). A class holding two counts compiled through the `I` before and has
  no fallback after. Pass: none lost in corpus and census, every other loss listed with a PARKED entry; else S3 stops and
  the user chooses. If no term needs the expansion, a follow-up deletes `expand_recs`, `Kind::Eta`, `compile_curried`
  and its expanded attempts (`compile_candidate` keeps two); the `Rec` terms then read `None`, declined. Before S3 also run the
  PARKED `BadTrace` entry's minimal terms and the finding's three through the S2 tree's `curry` (the landed expansion): a
  `BadTrace` there is fixed or declined without `builder_bug` before `expand_recs` becomes the only curry.
  As run (2026-12-15; two arms, the `I` curry and expansion alone, by the user's choice, the no-curry arm's loss being
  the 15 curried rows by their terms; the switch applied before the `BadTrace` tests): the landed curry had the
  `BadTrace` too, for a multi-binder `Rec` value whose body is a multi-binder `Rec`, fixed in 4f6e6d7b (the inner
  `Rec` is rebuilt as it is); k4's switch had a second one of its own (an identity of the base applied to an expansion
  read as an inserted redex), gone once the arm recognises no inserted redex; after both, no rejected trace in 30000
  generated terms per arm and no `builder_bug` in the generated terms put through the pipeline. Census and corpus: nothing lost
  (the pipeline replay's 1806 rows identical in both arms; the probe differs in the 15 curried rows alone, all
  `Accepted` and equal to `eval` in both, with fewer positions and less gate work without the `I`). Other losses: 75
  of 3312 typed templates and 6 of 3000 typed generated terms, one kind (`PARKED.md`, "Expansion alone declines a loop
  parameter that holds closures of two widths"). The pass condition is met. The expansion
  is needed (the 15 rows), so the no-expansion follow-up does not apply.
- S3 as built (2026-12-16; the numbers and run ids are in the "Landed as S3" paragraph of the finding): the pipeline
  replay, the probe and their wat equal the "expansion alone" arm of the entry gates, file for file; the oracle's census
  replay has no containment or width violation; no trace of 30000 generated terms is rejected. One behaviour the `I`
  hid: a lambda whose body is a bare `Rec` takes the expansion's binders into its own chain, the entry's included, so
  such an entry compiles at a larger arity (pinned by a test; `jit.rs` installs only for a call of the fragment's
  arity).
- Gate tests: a module built with another grouping than the reading's is `Rejected`; a nested and a flat site of two or
  more arguments in one module is `Accepted`; of the six crossed-width terms the gate accepts the two well typed.
  As built: the builder builds no module at any changed count (12 of 12 positions), so the first test pins that, and
  the gate's refusal of a forged width rests on `width_check`'s tests in `gate/tests/capturing.rs` and the planted
  faults; the other two are tests of `gate/tests/gate_shapes.rs` and `gate_reach.rs`.
- S2 as built (2026-12-15; the numbers and run ids are in the "Landed as S2" paragraph of the finding): the census
  replays keep every verdict through the pipeline and every flat uncurried module text on both routes; the direct route
  declines 5 terms it accepted, the marks' refusal of a dead branch (Goals); the probe loses no installed row and gains
  10; the oracle finds no containment or width violation; tables per module are at most 98 (direct route, as before)
  and 10 through the pipeline and in `compile_fuzz`, none over the cap; 18 planted faults each fail a test, two of
  them only after a test was added. One difference the Goals did not list was found, the lambda handed to a let-bound
  function, and accepted.
- `free_vars` `cfg(test)` (S1) is compiler-guarded. `peel` is not (`reach.rs` keeps whole-chain reads), and no text guard
  is written for it. Other new trusted code is covered by the tests of S2, not by a script.

## Parked on landing

Entries written in the commit that leaves each, with trigger: nodes keyed by hash (precision only); a self call in the
entry (untested); the marks' over-refusals and the `Rec`-value declines; rerun of the m3 fuzz and the oracle on a change
to `shape.rs`; the panic of `rec:k0_base_identity` under a dropped last capture (not investigated); the quadratic
`caps.iter().position` (unmeasured); the 18 positions past the 2000-node assert. `decided against`: refusing a
number-called head (Number marks). Added at S2's landing: the lambda handed to a let-bound function (Goals).
