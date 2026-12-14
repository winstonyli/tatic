---
status: draft
---

# Binder grouping in the reading

Item ID1 of `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`, under decision n1 (2026-12-12): how adjacent
binders group into functions is a property of how the module is read, not a rewrite of the term. Open decisions are
marked **Decide**; nothing is built until they are answered and this spec is approved (see "Second survey and the
decisions of 2026-12-12" for where they stand). The spike under "Checks"
has run (the reading alone): its counts are quoted where a decision uses them, and are in `docs/tier-cycle/`, "The
fold step (2026-12-11)".

## Why

`jit/specialise.rs#curry` makes a module unary by rewriting the term: every non-entry chain `\a b. e` becomes
`\a. I (\b. e)`, with `I = \z. z`, only so that `jit/shape.rs#peel` stops at each `I`. Each `I` is a lifted function
and a call the gate proves; the count and the cost are in the plan's ID1 and in `docs/tier-cycle/`, "The fold step
(2026-12-11)".

## Goals

- No identity is inserted, lifted, called or proved to group binders.
- The grouping is read from the term by the one trusted reading (`gate/reach.rs#closures`), which the compiler and
  the gate already both run. Nothing about it is an input the gate takes from the compiler.
- A module that compiles flat today is unchanged.

## What the code does today (checked against the tree at 7bf76e2c)

- `shape.rs#peel_abs` counts every leading `Abs`, so `\a b. e` is one function of two parameters in every reader.
  `shape::peel` is called by hash at seven sites outside `shape.rs` (`jit/compile.rs`: `Combinators::register` and
  `build_unchecked` twice; `gate.rs`: `captures`, `source_fn`, `width_check`; `gate/reach.rs#Slots::add`), and by
  `classify` for a literal root. The independent oracle `testing/closure_trace.rs` has its own `peel`.
- `reach::closures` walks the term once, then sets `nest`: every lambda used as a value has arity 1. A nested module
  reads each closure call one argument at a time; a flat one must pass `widths_agree`. A module that is neither is
  declined, and so is an under-applied literal lambda (`(args.len() >= m)` in `Slots::walk`, `Less` in
  `compile.rs#build_node`). A nested module can already hold a known call of two or more parameters: known roots are
  not values.
- `compile.rs#compile_candidate` then falls back to `compile_curried`: the rewrite, plus the eta expansion of every
  `Rec` of two or more binders that is bare or under-applied (`expand`, a checked `Kind::Eta` trace).
- `verify/decompile.rs` builds `Abs^arity(body)` per function, so a unary and a flat module of one term decompile to
  the same hash: translation validation cannot see the grouping, only the gate's reading can.

## Design

### The rule

A literal lambda with a chain of m binders takes `min(m, a)` parameters, and what is left of the chain is the lambda
its body returns. `a` is the argument count where the lambda is a call's head; where it is a value, `a` is 1 in a
nested module and m in a flat one. The entry and every `Rec` take all m (the host calls the entry with all its words;
a `Rec`'s self-call is recognised only saturated, `shape.rs#match_self_call`), and a `Rec` head with fewer arguments
than binders is not read, as today.

So `(\a b. e) x` is an exact call whose value is the closure `\b. e`, and `(\a b. e) x y` stays one known call.

`nest` stays the one fact about the module, with its meaning unchanged, and is decided as today plus one step: walk
with values at their whole chain; if every value has arity 1, nested; else if `widths_agree`, flat; else walk again
with values at one binder and apply the same every-value-has-arity-1 test, `None` if it fails (a `Rec` value of
two or more binders) or if the longer second walk spends `WALK_STEPS`. The first walk never declines for a reason the second would read: its declines do
not depend on how a chain is split.

### Where the count lives

`Positions` records each position's parameter count beside its term: a hash no longer fixes it (the same lambda can
be a head with one argument at one occurrence and a value at another), and `source_fn` and `width_check` meet a
position without its occurrence. `shape::peel` becomes `peel_at(store, h, limit)`, the one peel: it
unwraps a `Rec` if there is one and strips up to `limit` binders, `None` being the whole chain. All seven sites call
it with the position's count, `Slots::add` and `Slots::lambda` taking that count from the walk (`classify`'s for a
head, one binder or the whole chain for a value, the whole chain for the entry and a `Rec`). `specialise.rs#peel`,
which the specialiser's own beta steps still call, becomes a call of it.
`classify` gives a lambda head `min(m, a)` from the spine it already unwinds, and reads a `Rec` head with fewer
arguments than binders as `Shape::OtherCall`, so no reader keeps an arity test of its own. Inside `reach.rs`
the second walk is a private flag of `read`; nothing crosses the module boundary but `nest`, as now. `width_check`
gains `&Positions`; `captures` takes the position, so `closure_word` draws its occurrence first; the `CombinatorCall`
arm of `gate.rs#parse` checks `classify`'s count against the position's, since `occurrence` compares hashes only.

### What is left of the rewrite

`curry` becomes the expansion of `Rec`s alone: `R e1 .. ek`, R of n >= 2 binders and k < n (k = 0 only where R is not the entry), becomes
`(\x1 .. xn. R↑ x1 .. xn) e1 .. ek`, the eta redex applied to the arguments, with its `Kind::Eta` trace; the head
then takes k parameters by the rule. `compile_candidate` keeps its shape and its order (the expansion applied to arguments is a
beta redex, so it still runs after the specialiser): try the term, then its expansion, for the specialised term and then
for `h`; the expansion returns `None` when there is no such `Rec`, so no build is repeated. `Compiled.specialised` is
`Some` only for a specialised or expanded term, and the comments on `curry`, `compile_curried` and `Compiled.specialised` lose the inserted redexes' `BetaV` steps.

### The oracle

`closure_trace.rs` has no class solving, so it cannot decide "the widths disagree, read nested" itself. Its builder
reads a lambda head as `min(m, a)` and declines a `Rec` head with fewer arguments than binders, by its own code.
`check` builds the whole-chain tree and derives `nest` from it, as today; if the reading says nested and that tree
does not, `check` rebuilds with one binder per value, requires that tree to be nested, and runs and cross-checks
that tree. `cross_check` also compares each position's count with its own. So only "flat was unavailable" goes
unchecked.

### Trust

- The reading is `eval`'s: `eval` applies one argument at a time, so a grouping is faithful when every call of a
  function supplies exactly its parameter count. A head does by construction; a flat value is guarded by
  `widths_agree`; a nested value rests on `well_typed`, as today's nested modules do (`PARKED.md`, "Closures of more
  than one arity in one module"). New: a term whose widths disagree is read nested by the gate alone, where today
  it is read only after the curry.
- This adds `min(m, a)`, the count per position and the second walk to the trusted `shape.rs` and `reach.rs`, which
  the builder and the gate share.
- A builder that grouped otherwise than the reading changes the list of occurrences (the returned lambda appears or
  disappears), so the registry comparison fails, and its record at that position has another width, so `width_check`
  fails: `Rejected`, never `Accepted`. The count itself is not in the registry.

## Decide (q): how grouping is decided

Searched: the mode (it is `nest`), its carrier (the reading derives it), the under-application decline and the `I`
are removed. Tried and kept: the count per position (`source_fn` and `width_check` have no occurrence to derive it
from), the second walk (`widths_agree` needs the solved classes) and the flat reading (q3).

- q1 **Occurrence rule** (recommended; novel, no surveyed system groups binders per occurrence in a trusted
  reading): the design above.
    - Pro: no new concept; a let whose body is a lambda no longer forces the module unary, and `(\a b. e) x y`
      stays one known call where today's curry splits it; subsumes `PARKED.md`'s "The minimal curry rewrite set".
      Con: the trusted rule grows, and a hash no longer has one arity, which each of the seven `peel` sites
      must respect. It re-decides n1's wording.
- q2 **Module mode** (n1 as first worded): a `Grouping { Flat, Unary }`, on `CompiledFragment` or returned by
  `closures`; in `Unary` every non-entry, non-`Rec` `Abs` is its own function.
    - Pro: the rule is one line, a hash keeps one arity per module, and there is no count per position and no
      `min(m, a)`. Con: a mode bit beside `nest` in each reader (and, if on the fragment, an input the gate takes
      from the compiler); `(\a b. e) x y` and an expansion's
      head cost a closure and a dispatch each; the lambda-bodied let still turns the whole module unary.
- q3 **Always unary**: every non-entry, non-`Rec` lambda takes one binder; no flat reading.
    - Pro: the fewest concepts: deletes `Reach::nest`, `nest_calls`, the flat classes, `widths_agree`, the second
      walk and the count per position. Con: a saturated closure call of k arguments costs k dispatches and k - 1
      allocations on modules that are flat today, and it drops the goal that those are unchanged. The spike:
      every census term is still read, with 9670 positions against q1's 6368 (each a function the gate proves),
      5057 classes against 2057, and 1979 known callees split in 794 terms.

## Decide (r): a `Rec` used as a value or under-applied

Searched: tried reading a `Rec` of n binders as unary (not possible: its self-call needs all n arguments and the
self binder is not a value), and reading it as its own eta wrapper with no term behind the position (rejected: a
synthetic case in `Positions`, the registry comparison and `decompile`, and eta moves into the trusted reading).
Nothing removed yet; r2 would remove the expansion.

- r1 **Keep the expansion** (recommended): `expand`, `contract`, `eta_shape` and the `Eta` trace stay, without `I`.
    - Pro: no term that compiles today is lost. Con: the eta half of "Curry declines a base its replay cannot
      reach" stays, and so does `Compiled.specialised` for an expanded term.
- r2 **No expansion** (novel): such a `Rec` is declined and the term runs interpreted.
    - Pro: deletes `expand`, `contract`, `eta_shape`, `Kind::Eta` and the second compile attempt. Con: loses every
      term that compiles only by an expansion today: none of the 1806 census terms, 18 of the 54 hand-written rows
      (a partial application of a `rec`, the shape the 2026-11-18 work added).

## Second survey and the decisions of 2026-12-12

This section is newer than the Design above, which still describes q1; the Design is rewritten once the grouping
decision below is confirmed. Measurements are in `docs/tier-cycle/`, "The fold step (2026-12-11)".

What the survey added:
- All 136 terms the rule reads by a second walk are terms the curry is needed for today, so q1's retry is today's
  "build, decline, curry, rebuild" moved from the compiler into the trusted reader.
- A nested module's closure-call arities rest on typing, a flat module's on `widths_agree`; any option that reads a
  flat term nested moves it to the weaker footing (367 census terms). A check in `solve` can refuse an
  over-application in a nested module, but as spiked it also refuses over-applications behind a constant-false
  branch that the tests pin as accepted.
- Always unary's 3302 extra positions come from 1979 known callees of two or more parameters, 849 wide values in
  flat terms, and the further binders of chains of three or more (about 474 by subtraction, not counted).
- Options not in the Decide groups above: **values unary** (a lambda passed as a value takes one parameter, a known
  call still takes `min(m, a)`; deletes `nest`, `widths_agree`, the second walk and the flat branches of the
  readers; fitted gate work 12% above q1 and 7% below today), a **scan before the walk** (a value's count from its
  binder's uses; one walk, but a scan and a per-site flag), and for the expansion a **lean expansion** (each eta
  redex recorded when built, outermost first, the checker as the replay; deletes `strip`, `contract` and the
  replay, 70 to 90 untrusted lines by two readings, not run).
- The census cannot bound the expansion's demand (it holds installed forms, and its generators emit no `Rec`
  value); over the lib suite 10 hand-written terms compile through a trace with an `Eta` step.

Decisions (the user's, 2026-12-12): **values unary** for grouping and the **lean expansion** for `Rec`. Under values
unary a `Rec` of two or more binders passed as a value always needs the expansion.

Measured after that choice, and put back to the user: a flat closure call of two or three parameters does 2.0 to
4.0 times less work in wasmtime's fuel than the curried form on loops that only make the call (3 to 13 times in
wall time, cause of the excess not separated), and the curried form allocates a closure an argument that a tail
loop does not free (inferred from one memory fault). The loops are six synthetic ones, the worst case, and the
curried arm is today's whole `curry` output, identities included, so the cost of values unary alone is at most
this and was not isolated. Values unary gives up the flat form of 548 call sites in 367 census terms. **The grouping decision is open again until the user
confirms it against this.**

Measured for that decision (same finding, "Three more spikes and a survey"): the scan before the walk, as
sketched, keeps 244 of the 548 flat call sites; following a closure returned by an over-applied head's body it
keeps 545, in one walk and without `nest` or `widths_agree`; its positions are 4 above the rule's on the flat terms
and 32 below on the second-walk terms. Only the value counts are decided before the walk: the site's flag still
needs the walk's classes. That extension recognises one shape, and no builder has run on a module
with flat and nested sites together. For the expansion: the lean form works in a spike (suites pass with two assertions edited, net 51
lines out, `strip` stays while `I` exists); the generators cannot emit a term that needs the expansion, so its
demand is the 10 hand-written terms, all of which fail to compile without it.

2026-12-13: the lean `Rec` expansion is built (task i4, in `crates/tatic/src/jit/specialise.rs#curry`): `expand` records
each eta redex when it builds it and the trace emits them after the `I` steps, largest first, so a redex comes before any it holds (build order reversed, the first cut, fails when a later expansion equals a lifted inner one: the whole-branch review's finding, fixed with a test); `contract`, `eta_shape`,
the replay and the `rs` bookkeeping are gone, and the checker is the only replay. `compile_curried` keeps its bad-trace
alarm, and `curry` still returns `None` for a base that holds an `I (\..)` or an eta redex of its own (a scan of the base).

The extended scan was then built as a spike (same finding, "The extended scan built"): per-site forms build and
are accepted; the replay's verdicts do not change (it has no declined row); answers agree with the interpreter on
8 hand-written modules, and the census samples do not reach closure code. Gate work (kernel work, not time) is
0.839 of before, nearly all from 273 rows that leave the curry, with two terms costing more. `nest` and
`nest_calls` are deleted; `widths_agree` stays as a per-hop check, the one guard on the scan's counts. Open before
it could land: the containment oracle needs per-site arity, the new trusted code has no tests or mutants, four
refusal tests did not reach their assertions, the scan's two special cases want one fixpoint, and tatic-wasm's
suite was not run. No census module mixes wide flat and wide nested sites (counted by the earlier scan), so that
case rests on three hand-written modules.

2026-12-13, two more spikes (same finding, "The scan as one fixpoint, and a containment oracle that reads each
site"): the scan's use counts as one solver read every census row as the cases did and three of six hand modules
more grouped, at about twice the scan's lines; the containment oracle now derives counts and forms from its own
runs and finds no violation over the census, though a third of its counts and a sixth of its forms are copied from the reading where no run
reaches. Still open before the extended scan could land: the six crossed-width terms are now compiled and read, and
no test puts the new compiler's output for them through the gate; the new trusted code has no unit tests or
mutants; the goldens and route pins need new expectations.

Later on 2026-12-13 (same finding, "The six crossed-width terms through the gate, and the solver's cost"; a
spike, not landed): under per-site forms the gate accepts all six crossed-width terms, and for the three of them
that are ill-typed and cross at run time the accepted code is wrong. None installs: the JIT's type check, or for
one term with the specialiser its arity check, declines them before the gate runs. So the extended scan widens the
gate's existing reliance on the type check running first (`PARKED.md`, "Closures of more than one arity in one
module") to this class, where today the reading does not cover it. That is a cost to weigh in the grouping
decision. In the spike the solver has unit tests and mutants, and is quadratic on a chain of passes-on (a chain
of 256 is not read).

Last on 2026-12-13 (same finding, "A search for a well-typed counterexample, and number marks in the reading";
two spikes, not landed): a search over about 62700 well-typed terms found none whose accepted code is wrong; about 11000 of those
accepted without the specialiser, and 4700 with it, have a call site that closures of two nestings enter at run
time. And the reading can refuse the three wrong ill-typed terms itself, by marking number places and number
births on its classes (about 30 lines, no kernel work, no census row moves; 20 ill-typed hand shapes the gate
accepted are now declined by the reading, where the type check declined them). That is without the specialiser;
with it one of the three is rewritten to a two-argument fragment that was not run. So the
extended scan's reliance on the type check for this class can be removed, at the cost of one more rule in the
reading whose soundness argument is not proved and of four tests that pin the old order of declines.

After that on 2026-12-13 (same finding, "The number marks audited, changed-arity fragments run, number-called
heads, and a worklist solver"; four spikes, not landed): an audit of the walk against every term shape found each
either joined or declined and no accepted wrong term, an argument from code and tests, not a proof; fragments
whose arity the specialiser changed were run and none accepted was wrong, though there the type check, not the
marks, is still what keeps out the ill-typed ones that agree only by failing; a call of a number is safe to leave
to the empty table's trap, and refusing it too would buy no soundness and fail 20 more tests; and the solver as a
worklist is linear on the chain that was quadratic (a chain of at least 21800 is read where 253 was the limit), with the
same fixpoint on every reading compared. So of the costs above, the solver's would go if that spike lands, and the marks' premise is
audited but still unproved.

After that on 2026-12-13 again (same finding, "The engine without the type check, an open entry refused, `shape.rs`
audited, and the uncharged walk of `free_vars`"; four spikes, one landed): with the marks on, the engine with its
type check and its sample verify's verdict taken out installed no wrong fragment in the families run, so there the
marks carry soundness and the type check only narrows (an inference from finite runs); the reading now refuses an
open entry (landed); `shape.rs` matched three references everywhere compared, a fault in its `free_vars` fails
closed, and a fault in `classify`, `match_self_call` or `peel` shared with the builder is caught by `try_compile`'s
translation validation or `ir::check`, not by the gate; and the slow step is the uncharged quadratic walk of `free_vars` (and of
`peel_at`), which a memo in the reading removes, with the same walk left in `gate.rs` and `jit/compile.rs`. So the
number marks' cost above loses the worry that the type check is doing their work, and the reading's cost has a
second fix waiting beside the worklist solver.

## End-state fit

| Change | Where | Replaces | Deletes |
|---|---|---|---|
| The rule, the count per position, the second walk | `gate/reach.rs`, `jit/shape.rs` (`peel_at`, `classify`) | `shape::peel` | the under-application decline in `Slots::walk` (`args.len() >= m`; `build_node`'s `Less` arm becomes unreachable), which `classify` now answers; `specialise.rs#peel`'s body |
| Readers take the count from `Positions` | `jit/compile.rs`, `gate.rs`, `testing/closure_trace.rs` (its own rule) | `peel` by hash at the seven sites (test files peel an entry's whole chain) | |
| The expansion alone | `jit/specialise.rs` (`curry` renamed `expand_recs`), `compile.rs#compile_curried` renamed with it, and their callers in `jit/tests.rs`, `jit/compile/tests.rs`, `jit/specialise/tests.rs`, `gate/tests/baseline.rs` | the curry rewrite | `id`, `inserted`, `strip`, the `BetaV` half of the reverse trace, the base-holds-`I` decline, the `I` half of the specialise-before-curry rule |
| Docs | `docs/TOUR.md`; `docs/proven.md`, "A curried term is typable whenever its base is" (the `I` bullet, and the `I` in its eta bullet's example); the comments that describe the curry or its `I` in `jit.rs`, `jit/compile.rs`, `jit/lower_wat.rs`, `support/samples.rs` and `testing/test_corpus.rs`; `PARKED.md`, "Closures of more than one arity in one module" (the curry sentence); the cleanup plan's D1 record and ID1 (n1 as re-decided here) | | `PARKED.md`: "The curry's identity is a call the gate proves", "The minimal curry rewrite set", the `I` half of "Curry declines a base its replay cannot reach" |

## Checks the plan must carry

- Run 2026-12-12 (run `2026-12-12-s1-grouping-spike`; every census term is read, 59 of the curry's 251 flat, 192
  nested; at most 10 classes in any census module; tables against `MAX_TABLES` not counted): a spike, in a throwaway worktree: the reading change alone (`reach.rs`, `shape.rs`), counted over the census
  and the corpus: how many terms read flat, nested by the first walk, nested by the second, or `None`, against what
  `compile_candidate` does today; the table count per module against `MAX_TABLES`; how many terms compile today
  only by a `Rec` expansion (r2); and, for the terms that read flat, the closure calls of two or more arguments a unary reading would split (q3). A term
  that compiles today and is not read is a stop (but, under r2, one that needs an expansion). The spike's inputs include a two-binder lambda that captures and
  is partially applied (the second walk), and a `Rec` of three binders applied to two arguments whose result is
  called through a variable.
- Answers identical over the corpus and census; the `*_specialised.wat` goldens and `gate_work_census.txt`
  re-baselined, each diff read and the work change per row reported.
- Gate tests: a module built with another grouping than the reading's is `Rejected`; a nested module holding a known
  call of two or more parameters is `Accepted`.
- `gate/tests/gate_reach.rs#SHAPES` and its header comment are re-derived: the `Declined` rows whose widths disagree
  or that partially apply a variable become nested; the rows with a `Rec` value of two or more binders stay
  `Declined` (the second walk's `None`), and so do the rows `classify` reads as `OtherCall`; one new row spends
  `WALK_STEPS` in the second walk only. The other tests that pin today's declines are listed with the spike's
  counts.
- Guard: a `scripts/check/` check, with its own test, that fails on a tracked `crates/`
  `.rs` file that passes `peel_at` the whole-chain limit outside `jit/shape.rs`, the entry's read in `gate/reach.rs`
  and test code (no allowlist).
