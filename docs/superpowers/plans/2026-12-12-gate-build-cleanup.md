---
status: done
---

# Gate build cleanup: the curry's identity, the proof walk, and the code around them

Why now. `docs/tier-cycle/`, "The fold step (2026-12-11)", ends with three leads on what the gate's build costs: the
curry's identity is a call the gate proves, most of one term's build is normalising inside the proof walk, and a call
in one arm of an `if` doubles the entry's walk. This plan holds them as items, beside the cruft found in the same files.
Numbers not given here are that finding's.

The surveys: three read-only Sonnet agents on main at 561b5c2c, 2026-12-12 (the identity end to end; the proof
generator's walk; dead code, stale text and duplicated facts in `crates/tatic-wasm/src/machine/`,
`crates/tatic/src/jit/specialise.rs`, `crates/tatic/src/jit/compile.rs`, `crates/tatic/src/gate.rs` and PARKED's
entries on gate work). Claims below are the surveys' unless marked (checked). No survey ran a build or a count.

Baseline (checked):
- `cargo check --all-targets` on the three crates gives no warning; the surveys found no `#[allow(dead_code)]` in scope
  and all 12 `#[ignore]` tests named in `docs/runs.md`.
- Kernel work inside `prove` by worker (run `2026-12-12-m3-kinds`: the rows of `docs/runs/2026-12-11/k-probe-in.tsv`
  with the counters of `docs/runs/2026-12-12/patches/m-baseline.patch`, read by
  `docs/runs/2026-12-12/scripts/m_kinds.py`): pooled over the 16 distinct rows, 52% `shift`, 29% `whnf` steps, 19%
  `instantiate` (shift is 49 to 56% in every row); no `infer`, `nf` or `conv`. For `31007a8141` the walk's two `whnf`
  calls cost 405867 on the machine side (of it shift 130783) and 6035 on the source side (shift 1667); 190963 of its shift is
  outside them.
- In flight: worktrees `primrows` and `xgrid` are other sessions' (0 commits ahead of main; uncommitted work not
  inspected). Unmerged branches that touch files in scope: `lt-word` (32 ahead, `PARKED.md`: H2), `spike-i1-lift` (3) and
  `spike-j2-table` (4) (`machine/statement.rs`: H1, TH3), `w2check-base` (1, `jit/compile.rs`: H2, ID1). They are
  437 to 718 commits behind main, so a clean diff against them says little; this plan edits none of them.

## Order and decisions

Decided 2026-12-12: the order below ("p all"); D1 is its first option, grouping as a mode of the module (n1;
redesigned 2026-12-14 as the reading's extended scan with number marks, the spec
`docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`, whose S2 landed 2026-12-15); D2 is
keep both (o1). The options stay below as the record.

1. H1 (but its `Ins` bullet), H2: mechanical, independent, one suite run checks them together.
2. SP1: one instrumented build per crate, counts only.
3. D1, then ID1's own spec and plan; D2, then H3 if it changes anything.
4. TH1 to TH4 as SP1 and their states allow; shares are re-counted after each lands.

Check for every code item: `crates/tatic/tests/golden/gate_work_census.txt` unchanged where proofs are identical, the
census replay's verdicts unchanged, the suite; work counted before any timing.

The decisions' options:

**D1 (ID1's design).** Searched: tried dropping the marker altogether (possible: `eval`'s lambda is unary, the grouping
is the compiler's choice) and dropping the lifted let (possible, largest); the first removes most.
- **Grouping as a mode of the module** (recommended; derived here from the code's own constraint. Arity analysis in
  other compilers picks an arity per function; a whole-module mode tried on a decline was not found among them, from
  memory, not searched): `peel` and `classify` take flat or unary; `compile_candidate` tries flat, then unary; the mode
  travels on the fragment to every reader. Deletes the `I` insertion, `inserted`, `strip`, the reverse trace's βv half
  and the specialise-before-curry rule. Closes PARKED "The curry's identity is a call the gate proves" and "The minimal
  curry rewrite set", and the `I` half of "Curry declines a base its replay cannot reach".
    - Pro: the most deleted, no marker; Con: `Rec` chains keep their eta expansion; restates "the installed module
      decompiles to `t`", `docs/proven.md`'s curry typing claim and the 2026-11-17 spec's decline rule; not known
      whether unary mode costs a module more than today's curry does.
- **`Shape::Identity`**: `classify` reads `App(Abs(Var 0), arg)` as its argument, one arm in each reader.
    - Pro: about 40 lines; Con: the marker, `strip` and the ordering rule stay; closes the first entry only; the
      decompile check needs an `Id` node or an erased comparison; positions renumber, so goldens move; an over-applied
      `I` is not covered.
- **A let as an IR local**: no let is a lifted call; the identity is the let whose body is its variable.
    - Pro: covers every let; Con: keeps the marker, `strip` and the ordering rule, so `curry` shrinks less than under
      the first option; widens the frame, so `statement.rs` changes. SP1 counted the calls it would reach: 2082
      exact and 1144 over-applied calls of a literal lambda beside the 1117 identities (found after n1 was chosen),
      and a let costs gate build 13 to 18 thousand, about what an identity does (run `2026-12-12-s3-lets`): about
      twice the identities' total by estimate; not measured under another grouping.
- **A two-binder lambda in the term type** (`Lam(n, body)`).
    - Con: about 9 files, a new checked step, partial application in βv; deletes no more of `curry` than the first
      option.
- **A `Hold` marker node**.
    - Pro: the marker is structural; Con: a constructor in every pass, a checked step and an arm in every reader.
- **A shared law for identity calls**.
    - Con: the call stays; the callee's own proof is 828 of about 12024 a call.

Not measured for any option: whether the run-time compiler already inlines `I`, so the gain counted is gate work.

**D2 (H3).** Searched: tried deleting one of each pair; `testing/independence.rs` bans the shared walks
(`subterms`, `map_subterms`) in trusted files, so only the specialiser's copies can go. No option from outside the
code survived: the choice is between the two homes.
- **Keep both** (recommended; easier to undo): two walks written apart cross-check each other in the fuzz tests.
    - Con: 25 lines held twice.
- **The specialiser calls the checker's**: one walk, the two cannot disagree; widens two trusted functions to
  `pub(crate)`, as `mentions_binders` already is.

## End-state fit

| change | where it lands | replaces | deletes |
|---|---|---|---|
| ID1 | `jit/shape.rs` and its readers, as D1 decides | the `I` marker of `specialise.rs#curry` | under D1's first option: insertion, `inserted`, `strip`, half the reverse trace; two PARKED entries closed, one halved |
| TH1 | `machine/sim.rs#Sim` | `conts`, `cont_rel` | the continuation-only memo |
| TH2 | `machine/sim.rs`, `encoding/cx.rs` | per-step shifting of fixed names | named by SP1 |
| TH3 | `machine/sim.rs#prove` owns one `Ctxt`; `statement.rs#Ctxt::law` takes fuel and pads | a `Ctxt` per hypothesis; `proof_open`'s hand-built motive | the second copy of the law's shape; PARKED "One piece memo across `proof_open` calls" |

H1 deletes the copies it names (its `Ins` bullet adds one constructor home in tatic-wasm); H3 deletes only under
D2's second option; TH4 has no change yet; SP1 is throwaway and lands as a patch under `docs/runs/`.

## Items

**ID1. The curry's identity without a call.** `specialise.rs#curry` writes adjacent binders as `\a. I (\b. e)`
because `jit/shape.rs#peel_abs` reads `Abs(Abs e)` as one function of arity 2 and the compiler declines a literal
lambda applied to fewer arguments than its chain. `I (\..)` classifies as an exact call, so `I` is a position, a wasm
function and a call the gate proves; nothing downstream special-cases it. Readers of the grouping (checked by grep):
`jit/compile.rs`, `gate/reach.rs`, `gate.rs` (three sites), `jit/specialise.rs`, and in tests
`testing/closure_trace.rs`, which has its own flat `peel`, plus five test files that call `shape::peel`. Options: D1. Changes the reading the gate trusts.
**Held for** D1, then its own spec and plan; that plan's last task is `specialise.rs`'s step sites (the fold arm, the βv loop,
`distribute` and `contract` (deleted by i4, 2026-12-13) repeat one stop, replace, size-test and push sequence; `import`, `replace` and `strip` are
one rewrite with three leaf rules), sized against what D1 leaves.
**Own plan 2026-12-12** (`docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`, done
2026-12-16: the identity, `inserted`, `strip` and the `BetaV` half are deleted, `curry` is `expand_recs`): the
spec reads n1 as a rule of the reading with no mode value, and puts that and the `Rec` expansion to the user.
The expansion's half landed 2026-12-13 (i4, runs `2026-12-13-i4-base-lib`, `2026-12-13-i4-lean-lib`, `2026-12-13-i4-final`,
`2026-12-13-i4-fix-suite`):
`specialise.rs#curry` records each eta redex when `expand` builds it and emits the `Eta` steps largest redex first, so each comes before any redex it holds;
`contract`, `eta_shape`, the replay and the `R*` list are gone (`specialise.rs` +47/-76, tests +38). Over the lib suite's
90 distinct bases handed to `curry` (39 declined before and after, 51 curried) the result term is the same for all; 4
traces differ, in the order of two `Eta` steps and in the outer redex's form. That comparison is of the first cut, which
compared the base's own hashes and missed a held redex whose `Rec` holds an under-application (it returned a trace where
the old code declined); the landed scan rewrites and strips each lambda of the base (an existing test extended with the
case), and after it only the suites were rerun. tatic 389 passed, tatic-wasm 82.
The comparison rerun on the landed code (k2, runs `2026-12-13-k2-before2`, `2026-12-13-k2-after`; reader
`docs/runs/2026-12-13/scripts/k2_cmp.py`): `specialise.rs` as it was before i4 against the landed file, both under the
landed checker and the lib suite's 366 tests. Of 94 bases common to both arms, 40 are declined in both, none in one arm
only, the result term is the same for all, and the checker refuses no trace; 5 traces differ (one in `Eta` order, three
in order and the outer redex's form, one with three `Eta` steps where the old replay made two, which is the one test
the old file fails). These counts replace the first cut's 90 and 4.
Whole-branch review 2026-12-13 (i5, one reviewer over the plan's 13 commits; runs `2026-12-13-i5-review-eta-order`, `2026-12-13-i5-fix-suite2`): nothing critical, and nothing in the trusted files lets the gate accept more. One important finding, fixed: the `Eta` steps in reverse build order are refused by the checker when a later expansion equals an inner redex as an earlier one holds it, lifted (a debug panic in `compile_curried` where the old replay declined); the steps are now sorted largest redex first, with a test of both operand orders. Minor, fixed: `spec_check.rs#mentions_binders` private again, `testing/ins_mutate.rs` uses `Ins::get`, `set` and `konst`, the decline scan tests a set. Left: `frame_slot_check.sh` does not see an `==` test of the two names (none exists). tatic 390 passed, tatic-wasm 82. The grouping half is still open.

**SP1. Counters.** Spike, one patch as `m-baseline.patch`, one build of each crate it touches: (a) `shift` work by caller: the walk's name lookups and
rule scan, `Cx::at` in term building, the law hypotheses, inside `whnf`; (b) pairs `sim` meets twice that `conts` does
not catch; (c) per continuation-memo miss, whether an earlier pair is equal up to its captured values; (d) per census
term, exact calls to a literal lambda other than `I` (the lets). Results
are appended here and to finding 47.

**Done 2026-12-12** (runs `2026-12-12-sp1-phases3`, `2026-12-12-sp1-lets2`; `docs/runs/2026-12-12/patches/sp1-counters.patch`;
tables in `docs/tier-cycle/`, "The fold step (2026-12-11)"). All in kernel work, over variants of two terms; no time measured. (a) The walk's
machine-side `whnf` is 65% of the proof's work and holds 42% of its shift; the pieces and law hypotheses are 28% and
hold 46%; the walk outside its `whnf` is 3.4%. (b) 130 of 351 walk steps re-walk an earlier pair for `31007a8141`.
(c) In the doubled row 8 of 41 misses have an earlier pair at their depth with the same closed source head; 7 of them
differ in 10 to 13 subterms there and in 42 to 526 on the machine side. (d) 2082 exact and 1144 over-applied calls
of a literal lambda other than the 1117 identities. The frame-slot counter was added after all and reads 0.

**TH1. One memo on the walk replaces `conts`.** `sim.rs#sim` is a function of (binder depth, machine term, source
term); memoise it there, `Ok` results only, and delete `Sim.conts` and `cont_rel` (`cont_rel_walk` stays). It hits
wherever `conts` hits. `conts` is a `Vec` scanned on every call step. Not checked: that two scopes at one depth cannot
hold equal terms with different binder types (`conts` has the same exposure today). For a hash key `Expr` has no
`Hash` (checked); `tatic_kernel::persist` gives a `PExpr` that has one, at a cost not measured. A memo hit costs no
work, so this shows in time, not in the count, unless SP1(b) finds pairs. Size: 1 file, about 15 lines out, 8 in.
SP1(b) found pairs (130 of 351 steps for one term). If their `whnf` hits the region's memo, as expected and not
counted, the memo saves at most their share of the 3.4% of work outside `whnf`, plus time not measured.
**No saving, 2026-12-12** (run `2026-12-12-s5-rewalk-time`): the re-walked subtrees are 0.31% of the proof's
work and 0.06% of its time, so the memo is decided against as a speedup. As a simplification (one memo for `conts`
and `cont_rel`) it is parked (`PARKED.md`, "One memo on the walk in place of `conts`").

**TH2. Shift is half the proof's work.** (checked: baseline.) `sim_step` shifts the fixed names (`km`, `ks`, `ch`,
each rule's head and `bm`) to the current depth at every step and scans the rules per call step; `Cx::at` copies
module-wide marks per depth. Which of these the shift is, is not known. SP1(a): the walk outside its `whnf` is 3.4% of the
proof's work (`Cx::at` 3.3%; the rule scan does no kernel work), so the survey's candidate (heads as levels, `bm` cached per depth) is **decided against 2026-12-12**. What the
table leaves: shift inside the machine side's reduction (22% of the proof; the kernel's own substitution, or TH4's
lifted continuation), the pieces (TH3), and `Cx::at` on a variable (15% of the proof as one-node shifts, which a
direct `var` would not count; whether any time is behind that count is not measured, so it needs the user's word).

**TH3. `proof_open` builds from the statement's `Ctxt`.** `proof_open` makes a `Ctxt` per callee-law hypothesis and
one for the body, so a position's pieces are built up to m+1 times, and its motive rebuilds the shape of
`statement.rs#Ctxt::law` over the fuel and the pad slots. One `Ctxt` per `prove`, and `law` taking fuel and pads (the
statement passes N and 0), state the law once. The survey says pieces built at the head telescope's depth serve every
`proof_open`, against PARKED's reason for parking the piece memo: verify first. Also to try: deleting the eta-expansion
of each callee proof in `closed`. Evidence: the law hypotheses are 56972 of 702397 for `31007a8141` (their
construction only). Statement terms identical, but `Ctxt::law`'s signature and `Ctxt`'s owner are in a trusted file.
Size: 2 files, about 45 lines. Prerequisite of PARKED "One position per lambda and class" (several callers a position;
`closed` has no memo, checked). SP1(a): the pieces and the law hypotheses are 28% of
the proof's work, the bound on what this item saves. **Spike 2026-12-12** (run `2026-12-12-s2-th3-b1`, patch `docs/runs/2026-12-12/patches/s2-th3-b1.patch`): one `Ctxt`
per `proof_open`, built once at the head telescope's depth, with `Ctxt::law` as it is: the proof's work falls 13%
and gate build 10 to 14% on all 18 probe rows, every verdict kept (proof terms not compared with the baseline's).
So the saving needs no trusted change; `law` taking fuel and pads would only remove the motive's second statement
of the law's shape, expected to save no work (not run). Options: that
spike as it stands; it plus the `law` signature; or no hypotheses at all (one scope shaped like the statement, each
callee's closed proof applied at the call, which also gives `closed` its memo).
**Second survey and decision 2026-12-12.** The statement and every `proof_open` already build the same `Ctxt` at
the same depth (probe plus 9 head binders), so PARKED's reason against a piece memo does not hold inside one
`prove`. A proof used by value at a call's depth is a shifted copy the kernel infers again, so dropping the
hypotheses forces a closed proof per position and an instantiation of the law's type at every call; that option
also reverses S3 of `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`. A nested telescope in place of the
spike's cell does not fix the pieces' birth depth, since `Ctxt::real` memoises at its first caller's depth. Chosen
(a1): **one head scope** for the whole `prove`, hypotheses kept, each position's proof built once there (the
detail is the spike's, not separately decided). This supersedes the size and "statement terms identical" lines
above: the statement is untouched and the proof terms change. Spiked
(run `2026-12-12-c4-head-scope`, patch `docs/runs/2026-12-12/patches/c4-head-scope.patch`): all 18 rows accepted,
gate build 0.815 of the baseline and 0.924 of the shared-`Ctxt` spike, check 0.908. Not built. Before it lands: a
module where one callee has two callers, an assertion of the pieces' birth depth (the spike relies on build
order), the order errors are reported in (callees first now), the suite, and the gate-work goldens (they move: the
proof terms change). `law` taking fuel and pads stays open as a separate, additive step; the statement sharing the scope
(about 12% of build by estimate) moves the trust boundary and needs its own decision.
**Done 2026-12-12** (runs `2026-12-12-e3-sim-tests`, `2026-12-12-e3-wasm-suite2`, `2026-12-12-e3-tatic-suite`): `sim.rs#prove` binds the probe and
the head telescope once; `Head` builds the one `Ctxt`, each callee-law type and each position's proof there
(memoised, so a callee with two callers has one proof), the proof applied to its callees' proofs. `closed`,
`proof_open`, the eta lambdas, the per-position telescope and `choose_fn` and the per-hypothesis `Ctxt` are gone. A guard
(`Head::at_head`, an `assert_eq!` on the binder depth) refuses a piece, law or proof asked for under another binder,
with a test that it trips (`the_head_scope_refuses_a_piece_built_deeper`); a diamond test (`prove_takes_a_callee_with_two_callers`)
passes before and after; errors keep today's order (the entry's walk, then its callees in order; pinned by
`the_entrys_refusal_comes_before_its_callees`). Size: `sim.rs` +158/-93 and `sim/tests.rs` +88, plus the two goldens. Gate-work goldens (61 rows, every
verdict unchanged): census build 830659 to 699198 (0.842), check 604733 to 580087 (0.959); shape build 5366485 to
5245818 (0.978), check 3760555 to 3713378 (0.987). Suites: tatic-wasm 81 passed (78 and three tests), tatic 387 passed
in 7 binaries. PARKED's "One piece memo across `proof_open` calls" is replaced by "The statement and the proof share one
`Ctxt`" (the part left: the statement's own `Ctxt` is trusted and separate).
Added 2026-12-13 (i6, runs `2026-12-13-i6-ladder2`, `2026-12-13-i6-nomemo`, `2026-12-13-i6-suite`): a test of the memo,
`prove_work_grows_linearly_in_the_layers_of_diamonds`: kernel work over a ladder of 2, 4 and 6 diamonds is 64956, 125751
and 195040 (increments 60795 and 69289); with the memo bypassed it is 80149, 280466 and 1000447 and the test fails, while
`prove_takes_a_callee_with_two_callers` still passes. tatic-wasm 82 passed.

**TH4. The doubled walk under a call in one arm.** With a call in one arm the entry's walk goes from 97 steps to 203.
(checked, run `2026-12-12-m4-misses`) No depth miss was found: of the continuation memo's misses over the whole
proof (27 for the 97-step row, 41 for the 203-step row, 35 as installed) no earlier pair equals the missed one after
shifting, on both sides or on the machine side alone (the source side alone was not counted, and the counter was not run on a pair it should catch). The test cannot see a
continuation that differs in the values it captured, which is the survey's reading: the source continuation is a
closed head applied to them (`Cx::lift`), the machine's is built unlifted in `prog.rs#interp`. A fix would lift the
machine's too (trusted, changes every statement) and walk the remainder once over its captured values, with a counter
that fails when the shared walk is not taken (the a4a5 spike fell back silently). It would not remove the program
text `seq_step` and `cps` duplicate per `If`. Three joins were tried and rejected (PARKED "A join continuation at a
non-tail `If`"). A rival to weigh with it: entering a static `Call`'s callee directly and deleting `calls` and
`table`. SP1(c) fits the reading (same closed
source head with a few differing subterms, machine continuations differing in tens to hundreds), by counts only. **Second survey 2026-12-12** (run
`2026-12-12-s4-miss-pairs2`): read, 9 of the row's 41 misses have an earlier same-head continuation, each 4 binders
shallower, that lifted differs in 0 to 2 source arguments, each a variable, and in 1 to 9 machine subterms (SP1(c)
compared unlifted). So the reading holds for those 9: one remainder, walked once per copy over that copy's
variables; the other 32 misses have no same-head earlier pair. A fix proves
the remainder once for all its variables and applies it per copy; any build is its own plan.

**H1. Small duplicates.** Mechanical.
- `gate.rs#source_fn` returns an arity nothing reads (checked: one caller binds `_`, one tests `is_none`).
- `statement.rs#G::ret_s` is `ret_m` (checked: identical bodies); one name, about 8 call sites, no term changes.
- `sim.rs#check_code` repeats the per-record test of `machine.rs#shape_check`; one function both call.
- The `Ins` row builders (`get`, `set`, `konst`, `row`) are defined 20 times across 8 files' test code, not all
  with the same signature. One home would be a non-test constructor in tatic-wasm, a new public interface.
  **Second survey and decision 2026-12-12.** The count is 22 functions and 11 closures in 10 files, about 460 call
  sites, about 30 of them in production (`jit/lower_wat.rs`), so a test-support feature cannot hold them. `Ins`
  keeps its name string: the machine resolves a row by name in its own table and the toy-table test builds a table
  at run time. Chosen (b1): five constructors on `Ins`. The survey's shape for them, not separately decided:
  `row`, `at`, `get`, `set`, `konst` beside the enum, operands `i64`; the six deliberately ill-formed test rows use
  the same constructors, and a guard fails on an `Ins::Row` construction elsewhere.
  **Done 2026-12-12**: `Ins::at`, `row`, `get`, `set`, `konst` in `machine.rs` (operands `i64`; `lower_wat.rs` casts
  its `usize` slots and offsets at 11 sites); the 22 functions and 11 closures are deleted (`lower_wat.rs`'s `at` and
  `row_of` go with them: `row_of` stays as the class assert plus `Ins::row`), about 461 call sites and 28 literal
  constructions (6 of them the ill-formed test rows) now call them; 18 files, 351 lines in and 324 out. Guard
  `scripts/check/ins_row_check.sh` (it found 56 literal constructions in 12 files on the old tree, none now).
  Suites: tatic-wasm 78 passed, tatic 387 passed with the lib at 363 and no golden changed (runs
  `2026-12-12-e2-wasm-suite`, `2026-12-12-e2-tatic-suite`).
- A row's operand being a frame slot was two name tests in `machine.rs`. **Done 2026-12-12** (`d1584629`):
  `Row::frame_slot`, read by the shape check and `Entry::locals` (which now take the table); guard
  `scripts/check/frame_slot_check.sh`. Suites: tatic-wasm 77 passed, tatic lib 363 passed (runs
  `2026-12-12-c7-wasm-suite`, `2026-12-12-c7-tatic-suite`).

**Done 2026-12-12** (the first three bullets): `source_fn` returns the function alone; `ret_s` deleted, its four
uses are `ret_m`; `machine.rs#runs_to_word` is the one test of a body, called by `shape_check` and the proof generator
(`check_code` deleted). 6 files with H2's two headers, 25 lines in and 31 out, against about 26 estimated. Check: the
suite, 462 passed (run `2026-12-12-p1-h12-suite2`), which holds the gate-work goldens. The `Ins` bullet was done later (above).

**H2. Stale text and numbers held twice.** Mechanical.
- PARKED's two `Step::HoistInvariant` mentions name the future kind as `Kind::HoistInvariant` (the type is `Kind`
  now, checked); PARKED cites `machine.rs#Ctor`, which is in `machine/prog.rs`.
- `jit/compile.rs`'s header lists an under-applied literal lambda as compiled though `build_node` declines it
  (checked); `jit/specialise.rs`'s header does not cite the fold spec.
- PARKED's identity, duplication, join and step-budget entries restate finding 47's numbers: keep what, why and
  trigger, and link the finding.
- The identity entry's trigger has arguably fired on its own evidence (`7d83c31dce`, 1.012 times): reword it as a
  census share, and link "The minimal curry rewrite set"; cross-link the piece-memo entry with the `closed` negative.

**Done 2026-12-12**: the two headers; PARKED's `Kind::HoistInvariant` (three places) and `machine/prog.rs#Ctor`;
the identity, duplication, join and step-budget entries cite the finding for their numbers; the piece-memo entry
names the `closed` negative and TH3. Not done: the identity entry's trigger, since n1 makes the entry held for ID1's
plan (its status says so) and "The minimal curry rewrite set" closes with it.

**H3. The specialiser's private node count and closed test.** `specialise.rs#size` and `#has_free` are the same walks
as `verify/spec_check.rs#node_count` and `#has_free_var` (checked; above the node cap the two counts differ, which
no caller reads). **Decided against 2026-12-12** (o1): both walks stay, written apart.

## Considered and rejected

- Lifting `bs` closed: tried, +0.4 M on `doubling(12)`.
- Frames per callee, or a frame as a CPS tuple: the census's frames are 4 to 6 wide and no cost per slot is measured.
- Comparing fewer bits in `table`: the test is memoised per pair, not a per-call cost (survey, inferred).
- Removing the lifting numeral `d`: needs kernel cumulativity; nothing quadratic found.
- Merging the trusted and untrusted pairs (`import` and `spec_check.rs#copy`, `lift` and `shift`, `replace` and
  `replace_all`) or the binder-counting loops with `peel_abs`: apart by design, as D2's first option.
- Deleting `try_compile`, `compile_specialised_why`, `Decline`, `statement.rs#Clauses`: test entry points.

## Closed 2026-12-29

What was still open when this plan stopped, and where each went. Every other item is done or decided above.

- ID1 (the curry's identity): done by
  `docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md` (status done; the identity,
  `inserted`, `strip` and the `BetaV` half are deleted, `curry` is `expand_recs`), so "The grouping half is still
  open" above is stale and ID1's "Held for D1" is met; the two PARKED entries it was held for are gone.
- ID1's last task (the specialiser's step sites): `PARKED.md`, "One step sequence in the specialiser".
- TH1 (one memo for `conts` and `cont_rel`): `PARKED.md`, "One memo on the walk in place of `conts`".
- TH2's remainder (`Cx::at` on a variable, the shift inside the machine side's reduction): `PARKED.md`, "`Cx::at` on a
  variable, and the shift inside the machine side's reduction".
- TH3's `law` taking fuel and pads: `PARKED.md`, "`Ctxt::law` taking fuel and pads"; the statement sharing the proof's
  scope stays in "The statement and the proof share one `Ctxt`".
- TH4 (the doubled walk under a call in one arm): `PARKED.md`, "The doubled walk under a call in one arm", which
  "A join continuation at a non-tail `If`" points to.
- H2's reword of the identity entry's trigger as a census share: nothing left to do; the entry and "The minimal curry
  rewrite set" were deleted with ID1's grouping change (commit 06c48d72), so there is no trigger to reword.
