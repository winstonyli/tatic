---
status: active
---

# The applied entry: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: superpowers:executing-plans (the tasks share one interface change and
> run in order). Steps use checkbox (`- [ ]`) syntax. A step marked **STOP** ends the run until the user chooses.

**Goal:** The engine compiles a term `h` for calls of `n` arguments from the call itself, `applied(h, n)`, always,
caches every outcome at `(h, n)`, and deletes z1's second attempt and e3's skip once the typed family shows they take
no verdict.

**Architecture:** the spec's design; tests that edit the entry's code use one helper beside `with_entry` (r1).

**Spec (binding):** `docs/superpowers/specs/2026-12-21-applied-entry-design.md` (one source, decision m1; r1 in its
Costs). This plan adds no design beyond the rulings marked "Ruling" below. Findings: `docs/tier-cycle/`, "The applied
entry (2026-12-21)" (the spike bullets) and "The fold step (2026-12-11)" (i3). Evidence for the test conversions:
`docs/runs/2026-12-21/os_failures.txt` (29 failures by class, first assertion of each only) and
`docs/runs/2026-12-21/patches/one_source_p1_loop_form.patch` (the loop form's tests, converted and run).

## Global Constraints

- Prelude: `cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"`. Cargo uses this worktree's own
  `CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-applied` (`tatic-grouping` is the earlier plan's: not ours) and
  `-j 6`; delete the dir when Task 5 lands. Check the log for `Compiling tatic` before trusting a test count, and
  `(Get-PSDrive C).Free/1GB` (stop under 5) before the first build.
- Every cargo run goes through `run.ps1` (RUNS.md: `-Kind <kind> -Name applied-<task>-<what> -Affinity CFF -Command
  'set "CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-applied" && <cargo ...>'`, not timed). Per step: a targeted
  `cargo test -p tatic -j 6 --lib -- <filter>` (`-Kind probe`). At named points only: the whole `--lib`, the whole
  suite `cargo test -p tatic -j 6` (about 5 min warm, `-Kind gate`) and the typed family `cargo test -p tatic -j 6
  --lib -- --ignored the_typed_family_is_answered_as_pinned` (5 to 8 min, `-Kind sweep`). Detached runs get a watcher.
- Edit with the Edit tool, keeping each file's endings, read per file from the `w/` column of `git ls-files --eol` (`PARKED.md`,
  `README.md`, `ROADMAP.md`, `docs/proven.md`, `docs/benchmarks.md` and most `crates/` `.rs` files are CRLF; 17 `.rs` files, among them `gate_mutants.rs`,
  `loop_form.rs`, `modules.rs`, `gate_shapes.rs` and `tests/compile_fuzz.rs`, `docs/TOUR.md`, the goldens, the spec and
  this plan are LF).
- Before each commit: `bash scripts/check/all.sh` prints `all: ok`; `git add <explicit paths>` and `docs/runs.md`
  (the wrapper's rows); `git diff --cached --stat`; the message ends with the session's attribution line. Never push, tag or bump.
- A task starts from a clean tree (`git status --short` is empty): the stop rules' `git checkout` assume it.
- Size: split `jit/tests.rs` (953) or `jit/compile/tests.rs` (920) to a sibling if `wc -l` reads over 990 after Task 3.
- A count where a test has no call in hand: `crate::jit::shape::peel(s, h).map_or(0, |p| p.0)` (spec, Costs). Ruling:
  the integration tests cannot reach `peel` (`pub(crate)`): `tests/golden_wat.rs` passes each sample's written count as
  a literal, `tests/compile_fuzz.rs` the generator's `arity` or the `args.len()` it applies with.
- "The term compiled is `h`" is a hash comparison, `c.term.1 == h`: a store's hashes are content hashes.

## End-state fit

The spec's "End-state fit" table (`Stats::specialised`, `Compiled::specialised`, z1's attempt and e3's skip go), plus
these deltas: `body_pos` in `testing/ins_mutate.rs` beside `with_record`, replacing the entry-position addressing of
the tests Tasks 2 and 3 list and deleting `loop_form.rs`'s local `with_code`; the cache's `call_compiled` loses its
`debug_assert`; `PARKED.md` also loses "An entry that is a `Rec` is no longer installed". Guard: none added; the count is a required parameter of both drivers (a
compile without one does not build) and the engine calls only `compile_specialised` (in `try_install`; cite by symbol, lines move).

### Task 1: `spec_check::applied`, the trusted constructor

**Files:** `crates/tatic/src/verify/spec_check.rs`, `crates/tatic/src/verify/spec_check/tests.rs`; front matter of the
spec and this plan (`status: active`).

**Interfaces:** `pub fn applied(store: &TermStore, h: Hash, n: usize) -> Option<(TermStore, Hash)>`, after `check`:
`None` when `has_free_var(store, h, 0, ..)`; else `copy` into a fresh store, `n` applications to `Var(n-1) .. Var(0)`,
`n` `Abs`, unshifted (the body of `docs/runs/2026-12-21/patches/one_source.patch`'s hunk, which compiled and ran).

- [ ] Tests first, appended to `spec_check/tests.rs`: `applied_is_the_call_closed_over_its_arguments` (for a chain at
  its count and called short, an entry answering a function, a root `Rec`, a division: the term equals the parsed
  `(lam (w1 .. wn) (SRC w1 .. wn))`, and `apply_term` on it equals `apply_term` on `h` for three argument vectors,
  errors included); `applied_at_zero_is_the_term_and_an_open_term_has_none` (`applied(h, 0)` is `h` by hash; `\. Var 1`
  is `None` at 0, 1 and 2).
- [ ] Run `cargo test -p tatic -j 6 --lib -- verify::spec_check`. Expected: build error, ``cannot find function
  `applied` ``.
- [ ] Implement; the header paragraph after the η paragraph is the spec's "The design" paragraph. Rerun. Expected:
  `test result: ok`, the two new tests and the independence test (`spec_check.rs` imports only `lang::term`) passed.
- [ ] Commit the four files and `docs/runs.md`: `spec_check: applied, the call closed over its arguments`.

### Task 2: `body_pos`, on today's driver

**Files:** `crates/tatic/src/testing/ins_mutate.rs`, `gate_mutants.rs`, `loop_form.rs`, `gate.rs` and `capturing.rs` under
`crates/tatic/src/gate/tests/`, `crates/tatic/src/jit/tests.rs`.

**Interfaces:** `pub(crate) fn body_pos(frag: &CompiledFragment) -> usize`: the `p` of an entry whose code is exactly
`local.get 0 .. local.get (width-1)` (width at least 1) in order then `Call(p)`, else `frag.entry_pos`. Ruling: named for what it returns
in every module (the p1 patch's local `loop_pos` names the case it was written for), and exact where the p1 patch
accepted any `local.get`s: the wrapper forwards in order (os_failures.txt shows `[get 0, get 1, Call(0)]`).

- [ ] First, run the filter of the Run step below and note its passed count (the baseline).
- [ ] Implement beside `with_record`, comparing with `Ins::get(i)` and `Ins::Call(p)` by equality or pattern (a literal
  `Ins::Row { .. }` outside `machine.rs` trips `ins_row_check`, a pattern naming both `local.get` and `local.set`
  trips `frame_slot_check`). Its wrapper branch has no subject until Task 3, whose tests pin both branches and the
  negative cases (gets out of order, an extra instruction, width 0: `entry_pos`); here every routed subject's
  `body_pos` equals its `entry_pos`: check it by a temporary `assert_eq!` in `check`, `code_of` and `at_each_site`,
  run, remove. Each conversion keeps its own "the mutant changed the body" assert.
- [ ] Route through it, with a fragment's record read as `frag.records()[p]` and edited by `with_record(frag, p, ..)`:
  - `gate_mutants.rs`: `check`, `code_of` and `at_each_site` (whose self call is `Call(p)`, not `Call(0)`).
  - `loop_form.rs`: the p1 patch's hunks with `body_pos` for its `loop_pos` (`run`, `callee_of`; `with_code` goes).
  - `gate.rs`: `covered_code_with_an_unreadable_line_or_ill_formed_is_rejected_and_not_installed` and
    `extra_calls_in_covered_code_are_rejected_not_uncovered` (its `Call(entry)` becomes `Call(p)`).
  - `capturing.rs`: `a_width_zero_pointer_record_fails_the_width_check` (factorial's body record).
  - `jit/tests.rs`: `the_gates_verdict_is_final_for_covered_terms`.
  Ruling: the two tests that pass either way edit factorial's entry (r1), and left alone would edit the wrapper
  unnoticed. Tests that edit a root `Rec` through `unspecialised` (`gate_mutants.rs`'s `looped`, found by search) stay
  on the written module: the support stays under r1, not a kept second driver.
- [ ] Run `cargo test -p tatic -j 6 --lib -- gate::tests::gate_mutants gate::tests::loop_form gate::tests::gate
  gate::tests::capturing jit::tests::the_gates_verdict`. Expected: `0 failed`, the baseline's passed count, every
  mutant at its recorded layer (the five lambda subjects of `the_six` are inferred to hold their body in the entry).
  A moved count or layer: `git checkout` the task's files (not `docs/runs.md`), report.
- [ ] Commit (with `docs/runs.md`): `tests: address the record holding the body through ins_mutate::body_pos`.

### Task 3: The pipeline takes the call's count, and the cache is keyed by term and count

**Files:** `crates/tatic/src/jit/compile.rs`, `crates/tatic/src/jit.rs` (module doc steps 1 and 3, `CacheEntry`,
`JitEngine::cache`, `apply`, `compile_verify_and_apply`, `try_install` and its typing comment, `prove_install`'s doc,
`is_kernel_verified`, `call_compiled`, the `Stats::specialised` field and its count), every caller of the two drivers,
of `is_kernel_verified` and every reader of `specialised` (`baseline.rs`, `gate.rs`, `gate_mutants.rs`, `held_out.rs`,
`replay.rs`, `typed_family.rs`, `capturing.rs` and `modules.rs` under `gate/tests/`; `jit/compile/tests.rs`,
`jit/tests.rs`, `jit/specialise/tests.rs`, `verify/decompile/tests.rs`, `lang/syntax/tests.rs`, `bin/demo.rs`,
`bin/repl.rs`, `tests/compile_fuzz.rs`, `tests/golden_wat.rs`; `testing/fuzz_gen.rs`'s two comments), `docs/TOUR.md`
and `README.md`, the goldens `crates/tatic/tests/golden/typed_family.txt`,
`crates/tatic/tests/golden/gate_work_census.txt` and three `_specialised.wat`, `docs/proven.md`, `docs/benchmarks.md`.

**Interfaces:**
- `pub struct Compiled { pub frag: CompiledFragment, pub term: (TermStore, Hash) }`: the store and term compiled,
  `applied(h, n)` or a checked rewrite of it, always the gate's proof term.
- Both drivers take `n: usize` after `h`; `compile_specialised_why` is `applied` or `Err(Decline::Outside(Why::Open))`,
  then `let sp = specialise(&s, a); compile_candidate(s, a, sp)` (spec, Interface).
- `fn compile_candidate(store: TermStore, ..)` takes the store by value (`TermStore` is not `Clone`) so its last arm
  returns `term: (store, h)`; its two test callers rebuild the corpus term for their later `try_compile`.
- `jit.rs`: (spec, Interface) `try_install` returns `Result<(), CacheEntry>`, calls `compile_specialised(terms, h,
  nargs)` and proves `c.term`; `CacheEntry::Compiled { func, _module, hp_global }`.

- [ ] Tests first. `jit/compile/tests.rs`: `each_kind_of_entry_compiles_from_its_call`, one row per kind, each
  asserting `frag.arity` and the term compiled: a chain at its count (term `h`, WAT equal to `try_compile(h)`'s); a
  root `Rec` (term `applied(h, 1)`, an empty trace, WAT equal to `try_compile` of it, replacing
  `a_term_with_nothing_to_specialise_compiles_exactly_as_try_compile_does`; also asserting `ins_mutate::body_pos` is
  the callee of the wrapper, not `entry_pos`, and on the chain row equals it; `body_pos`'s negative cases on edited
  fragments); an entry answering a function at its call's count (arity 2, term not `h`); a chain called short
  (`(lam (x y) (add x y))` at 1: arity 2, the engine's decline); an entry answering a function with a `Rec`-short
  term, `(lam (x) (REC x))` with `an_entry_that_returns_a_rec_called_short..`'s `REC` (a plain nested lambda hashes to the chain); a count of 0 on a closed term the specialiser leaves
  alone (an `App(Rec, Lit)` of arity 0: term `h`); an open term at 1 (`Err(Outside(Open))`); and a root `Rec`
  padded to tree size `16385 - 3n` (declines; `16384 - 3n` compiles; spec, Costs; a padding helper local to the test,
  as `doubling` gives powers of two only; padding that depends on variables, or the specialiser folds it; not run: a
  mismatch is reported). `jit/specialise/tests.rs`:
  `the_applied_term_of_an_entry_is_typed_whenever_the_entry_is` (two entries answering a function: `well_typed` at 2
  holds of `h`, of `applied(h, 2)` and of its specialised term). `jit/tests.rs`:
  `a_call_at_another_count_is_declined_at_that_count_only` (factorial at 0 args: `NotCompilable` at `(fact, 0)` and the
  interpreter's answer; then `[5]` installs; `is_kernel_verified(fact, 1)` and not at 0; `stats.compiled == 1`; and
  `(lam (x) ((rec f (a b) ..) (add x 1)))` at 2 agrees with `eval`, installs, and is not verified at 1; never run, a
  failure of that one assert is reported, not a reason to revert). Delete
  `a_mismatched_arg_count_does_not_poison_the_cache_and_is_served_by_the_interpreter`. Run `cargo test -p tatic -j 6
  --lib -- each_kind_of_entry the_applied_term_of_an_entry jit::tests`. Expected: build errors on the new arities.
- [ ] Implement the driver, `compile_candidate`'s owned store, `compile_expanded`'s returns (`term:` its `c.store`
  or `sp.store`), `Compiled`'s doc and the claim in `compile_specialised`'s doc: `applied(h, n)` answers what `h`
  answers at `n` arguments (`spec_check.rs`'s header), then at most three checked traces from it, as today. The cache:
  `apply` looks up `(h, args.len())` (a `Compiled` calls, a decline interprets, a miss goes on);
  `compile_verify_and_apply` counts and caches every `Err`; `try_install`: `NotCompilable` for no compile or `frag.arity
  != n`, then `well_typed(terms, h, n)`, instantiate, `verify(.., n)`, `prove_install` on `c.term`; `call_compiled`
  loses its assert. Comments: the typing check is on `h` at the call's count, the compiled term having the same type
  there (`docs/proven.md`).
- [ ] Migrate mechanically: each call passes a count (the `apply`'s, else `peel`'s, per Global Constraints; the repl's
  call and its tests: 0; the demo: each of its calls'); `is_kernel_verified` gains the same count;
  `c.specialised.unwrap_or((s, h))` and `map_or((&s, h), ..)` read `c.term`; `specialised.is_none()` reads `c.term.1
  == h`, `is_some()` reads `!=`; `stats.specialised` leaves every tuple it is in. Ruling, the readers whose meaning
  moves: `compile_fuzz.rs`'s "compiled from h'" counter and its assert message (line 537) count `c.term.1 != h` (floor `SEEDS / 10` holds);
  `replay.rs`'s form cell is `source` when `c.term.1 == h`, else `specialised` (its comment at line 93 cites BASELINE's
  "`specialised: 1`", reworded with the cell); `gate/tests/gate.rs#compiled(build)` has no count parameter: it passes `peel`'s; `BaseRow::specialised` goes with the stat; `tests/golden_wat.rs` gains a written-count field in its
  sample table, and its two `c.specialised.is_some()` asserts (lines 102, 140) read `c.term.1 != h`;
  `typed_family.rs#outcome` computes `n` as the least of `0..=6` with `well_typed(&s, h, n)` (i3's `count` column),
  panics where none is or `frag.arity != n` (a golden label for neither), else answers the gate's verdict on
  `c.term`; the "not typed at its count" branch goes. The `stats.specialised` asserts at `jit/tests.rs:78,112,617,628,813`
  become `c.term.1 != h` where a `c` is in hand, else go (their "installed from a rewrite" coverage is
  `each_kind_of_entry`'s).
- [ ] Debug builds never compile `a_trace_the_checker_rejects_falls_back_to_h_and_is_counted_in_release`
  (`cfg(not(debug_assertions))`, reads `c.specialised`, calls `compile_candidate` then `try_compile(&s, h)`): migrate it
  too (rebuild the term for `try_compile`, as `compile_candidate` now owns its store), then `cargo test -p tatic -j 6
  --release --lib --no-run` (`-Kind probe`; a cold release build with wasmtime, duration unmeasured, inference: over
  10 min; re-check C: free space first and `peak_commit_mb` in `run.json` against the 12 GB cap) must build.
- [ ] Run `cargo test -p tatic -j 6 --lib`. Expected: the three new tests pass, and every failure is one of
  os_failures.txt's 29 less Task 2's 11; any other failure: **STOP**, `git checkout` the task's files and report it.
- [ ] Convert class (a), asserting the term compiled where the old test asserted "as written":
  `compiled_nested` and `the_mixed_arity_closure_loop_installs_nested_through_the_gate` assert `c.term.1 == h` (their
  subjects are lambdas, bar the closed `mixed_arity_closure_loop` at count 0, none a root `Rec`; the applied spine
  contracting back to `h` is an inference from j2's 1189 identical modules, a row where it does not is a finding,
  reported, not loosened); `a_checked_specialisation_that_does_not_compile_falls_back_to_h` becomes
  `..._falls_back_to_the_applied_term` (term `applied(h, 1)`, WAT `try_compile` of it);
  `an_oversized_source_compiles_without_consulting_the_checker` asserts the term is `applied(h, n)` (confirms the
  spike's inference that it is compiled unspecialised).
- [ ] Convert what needs the new module: `capturing.rs#pointer_called_directly` takes `build: &dyn Fn(&mut TermStore)
  -> Hash` (the record `p` the entry's one `Call` targets, read from the unmodified fragment before any edit, to the `Pointer` layout, the env word at the entry's call into it; not `body_pos`: the let-bound entry has width 0, so `body_pos` is `entry_pos`, and the spliced wrapper no longer forwards; its three callers pass
  `tc::let_bound_factorial_10`, and `gate_mutants.rs`'s `&pointer_called_directly` subject becomes a closure
  `&|| pointer_called_directly(&tc::let_bound_factorial_10)`); `factorial_in_the_pointer_layout_is_accepted` is `pointer_called_directly(&factorial)`
  `Accepted`; `step1_capture_mutants_are_rejected`'s factorial arm builds the same and edits that record `p` (the one with the `Pointer` layout; never `body_pos` of the spliced fragment) with
  `check_frag` and `with_record` (its entry no longer forwards, so not through `check`); the two oversized-term tests
  (`a_direct_width_that_disagrees_with_its_captures_is_rejected_by_pairing`, `step1_capture_mutants_are_rejected`)
  read `$c0` at position 1, the one the new module gives it (os_failures.txt's dump): their `position 0` text becomes
  `position 1`, as are their `records()[0]` and `with_record(.., 0, ..)`, the rest of each assert kept; `modules.rs#swapped_call_indices_are_rejected` skips `entry_pos` in its swap loop where
  `body_pos != entry_pos` (the swapped wrapper meets Pairing first and would mask the Walk layer of the loop and callee
  records: none weakened; inference, not run, that Walk then holds) and gains one row swapping the wrapper's own calls, at
  Pairing; `#call_site_mutants_are_rejected` re-records layers and totals from one run, only where the wrapper site is
  the one mutated, as its comment says they were. Ruling (round 4; `site_mutants` retargets every site to every position, wrapper included): a wrong callee that
  is the wrapper (`entry_pos`, where `body_pos != entry_pos`) closes a call cycle, `NotCovered` not `Rejected`
  (os_failures.txt: `tail_recursive_loop_with_pap`, site 0 in position 0 -> `Call(2)`), so `site_mutants` skips it,
  its comment saying why; every other mutant stays `Rejected` and none is weakened. Read `wrapper site -> itself` as
  the same cycle (inference, not run); a mutant that is neither `Rejected` nor that cycle is a finding, reported.
- [ ] Run the converted tests alone (`--lib -- <their names>`). Expected: `0 failed`.
- [ ] Goldens, each reviewed against `git diff` before staging:
  (`UPDATE_GOLDEN=1` reaches cargo as `-Command 'set "UPDATE_GOLDEN=1" && set "CARGO_TARGET_DIR=..." && cargo ..'`.)
  - `--test golden_wat` with it: exactly the three root-`Rec` files move (`partial_application_loop_`,
    `capturing_closure_loop_` and `tail_recursive_loop_with_pap_producing_root_self_call_arg_specialised.wat`).
  - `--lib -- census_gate_work` with it: exactly the 15 rows of os_failures.txt (14 root `Rec`s and
    `oversized_source_with_a_shrinking_step`), all up.
  - `--lib -- --ignored --nocapture print_baseline_rows print_membership_rows`, pasted into `BASELINE` and `MEMBERSHIP`:
    in `BASELINE` the `specialised` column goes and `tree` (of the compiled term) moves for the root-`Rec` rows (`3n`
    nodes, `n` its binders, for a row not specialised before, so `gcd`'s 15 reads 21 and the oversized row 8196 to 8199; a row that was moves by another amount: the pasted output decides), its doc comment loses "`specialised`"; in `MEMBERSHIP` exactly the
    five root `Rec` rows go `single_entry: false`.
  - The typed family with it, `-- --ignored the_typed_family_is_answered_as_pinned` (`-Kind sweep`). The golden moves
    because of the count the test passes, not the driver: the test calls `compile_specialised_why` per term, and
    `typed_family.rs#outcome` now passes the least typed count (above) where today's golden is each term's `peel`
    count. Compiled at its own `peel` count, the one-source spike gives all 1918 outcomes identical to today's (runs
    `2026-12-21-osfam-control` and `2026-12-21-osfam-spike`): 1390 `Accepted`, 228 `Kind`, 146 `ShortRec`, 128
    `OwnName`, 19 `CmpValue`, 4 `Width`, 3 over the work budget (today's tally, in the file before this step).
    `git diff crates/tatic/tests/golden/typed_family.txt` gives exactly (i3's tally, section "The fold step
    (2026-12-11)"; 1737 is also section 48's count without the own-name spike):

    ```
    1918 distinct of 2000 draws
    1737	Accepted
    3	NotCovered: over the work budget of N
    25	declined Outside(CmpValue)
    138	declined Outside(OwnName)
    15	declined Outside(ShortRec)
    ```

    Any other line: `git checkout -- crates/tatic/tests/golden/typed_family.txt`, **STOP**, leave the rest uncommitted and report.
- [ ] `docs/proven.md`: a section before "An expanded term ..." on the applied term (spec, "What is trusted", third
  bullet; the parenthetical is this plan's own sketch, not the spec's: a copied value keeps the constraints its source met, a dropped one drops its own, a condition made constant
  types the taken arm), citing the specialise test; in "What's actually proven", the `h ≡ h'` line gains "from `applied(h, n)` at `n` arguments (`spec_check.rs`'s header)"; its `is_kernel_verified` line and
  `docs/benchmarks.md:42`'s gain the count; grep `docs/proven.md`'s other install-claim sentences (lines 195-251) and
  `docs/related-work/18-a-mismatched-call-arity-could-permanently-poison-the-jit.md` (its cache-poisoning story now
  holds per count) for the old key and the "specialised" install form, and fix each hit.
- [ ] `docs/TOUR.md` step 5: `compile_specialised` compiles the call
  `crates/tatic/src/verify/spec_check.rs#applied` (an open term declines), the expansion as today (no task name or date in the TOUR); steps 2
  (the term's identity and, with the call's count, the cache key), 3 (a hit at `(h, n)` calls, a decline interprets), 4
  (every decline cached at its count) and 7 (the arity and type check at the call's count); the glossary: "CacheEntry"
  (per term and count), "Installation gate" and a line "Applied term"; step 3 keeps its `has_wasm_room` sentence. `README.md`: the compile paragraph names the call
  as the source, in one clause; identical terms share one cache entry per call count. `bash scripts/check/tour_check.sh`.
- [ ] Whole suite (`-Kind gate -Name applied-t3-suite`), bins' tests included. Expected: `0 failed` on every binary,
  the 41 pinned verdicts and installs unchanged (`BASELINE`'s `installs` and `compiled` columns did not move);
  `wc -l` of the two big test files under 990. Any failure: **STOP**, `git checkout` the task's files (not `docs/runs.md`, and delete a new sibling file), report.
- [ ] Commit (all files above and `docs/runs.md`): `compile: the pipeline takes the call's count and compiles the
  call, and the cache is keyed by term and count`, naming the moved goldens and the run ids.

### Task 4: Delete z1's second attempt and e3's skip

**Files:** `crates/tatic/src/jit/compile.rs` (`compile_expanded` and its doc; `compile_specialised`'s claim),
`crates/tatic/src/jit.rs` (the typing comment's clause on an expansion specialised after),
`crates/tatic/src/jit/compile/tests.rs`, `docs/TOUR.md` (step 5: no second attempt). `compile_expanded`'s signature is
unchanged.

- [ ] Rewrite the test first: `an_entry_that_returns_a_rec_called_short_on_values_takes_the_binders_left` becomes
  `an_entry_that_returns_a_rec_called_short_compiles_at_its_calls_count`: for the arguments `x`, `3` and `(add x 1)`,
  at count 1 `Err(Outside(ShortRec))`, at count 2 arity 2 and a term other than `h` (no spike behind the count-1 declines
  of `x` and `3`, nor the `(add x 1)` row at count 2: if one fails, report it, do not loosen it). The comment of
  `an_expanded_term_still_over_the_tree_size_is_declined` drops "and the second attempt declines too".
- [ ] Run `cargo test -p tatic -j 6 --lib -- called_short_compiles_at_its_calls_count`. Expected: 1 failed, on the
  `x` row at count 1 (the second attempt compiles it at arity 2).
- [ ] Delete everything in `compile_expanded` after its first `try_compile_why`; its doc drops the paragraph on the
  contraction tried second; the claim is at most two checked traces (`a -> sp.term`, then `e -> sp.term` or `e -> a`).
  Rerun. Expected: `0 failed`. Then grep for what only it used: "second attempt", `Decline::further` (stays:
  `compile_candidate` still uses it; edit its doc "the specialised term's before the source term's" only),
  `compile/tests.rs` near 681 and 902, and `docs/TOUR.md` step 5's clause "an expansion that does not compile, unless ..., is specialised once (...), that trace checked, and compiled" (delete it); fix each hit.
- [ ] The check that gates the deletion, in one run (`-Kind gate -Name applied-t4-check`): the typed family with no
  `UPDATE_GOLDEN`, then the whole suite. Expected: the family passes against Task 3's golden (1737 `Accepted`, the
  tally unchanged from Task 3's, not from the 1390 tally: that move was Task 3's count change, already committed, i3
  and j3 measured it so, section 48), and `0 failed`. Stop rule: a golden moved against Task 3's committed file or a
  failing pinned test is a verdict only the second attempt takes: `git checkout` `jit/compile.rs`, `jit.rs`,
  `jit/compile/tests.rs` and `docs/TOUR.md`, write the rows into section 48 with the run id, **STOP** (the spec says
  the attempt then stays and the spec is amended).
- [ ] Commit: `compile: delete z1's second attempt and e3's skip, which the applied source leaves idle`.

### Task 5: Close the docs

**Files:** `PARKED.md`, `docs/tier-cycle/15-the-jit-and-the-target-machine/48-the-applied-entry.md`, the
applied-entry spec and this plan (front matter `status: done`). The self-ref spec is left alone.

- [ ] `PARKED.md`: replace "An entry that answers a function is compiled at its own count" and "A term that answers a
  function is not compiled at the count it is called with" by one line, **Eta at the entry as a checked step**,
  decided against 2026-12-21: the install's claim is about the call, and `spec_check::applied` makes the call the
  source with no positional side condition (spec; evidence `docs/tier-cycle/`, "The applied entry (2026-12-21)").
  Delete "An entry that is a `Rec` is no longer installed" (r1 is built: the tests follow the engine's module and the
  support stays, nested `Rec`s using it). Its r1 text lives in the applied-entry spec's Costs, last bullet, which drops
  its cite of the entry (the self-ref spec's nested-only bullet, lines 22-25, already says it; that file has another
  session's pending edits and stays untouched). Also delete the applied-entry spec's "Design only; nothing is built"
  (line 7). Grep `PARKED.md` (lines 465, 938, 1002: 465 and 1002 say the cache is keyed by the term alone),
  `ROADMAP.md`, `README.md`, `docs/TOUR.md`, `docs/proven.md`, `docs/benchmarks.md` and the specs for the old titles,
  "second attempt", "cache key", "keyed by", "own count", "not typed at its count", "unbuilt" and "applied entry first"
  (self-ref spec lines 92, 144 go stale: report them, they are the other session's); dated bullets of section 47 stay.
- [ ] Section 48, one bullet: built 2026-MM-DD; the run ids of Task 3 (goldens) and Task 4 (family unchanged after the
  deletion); what stays open: the own-name design (`docs/superpowers/specs/2026-12-19-self-ref-design.md`) needs no
  entry rule.
- [ ] Spec and plan `status: done`; delete the `tatic-applied` target dir. `bash scripts/check/all.sh`: `all: ok`.
- [ ] Commit: `Applied entry: close the parked entries, the tour and the findings`.

## Assumptions and unverified

- os_failures.txt holds each test's first failing assertion only: a converted test may fail further down, so each is
  run alone after its conversion. Left unrun by design: the mutant layers after the `body_pos` conversion, the
  `swapped_call_indices` layers and `pointer_called_directly` on factorial. `factorial_in_the_pointer_layout_is_accepted` (a Direct wrapper calling a Pointer loop record, `Accepted`) is a new shape, not run: a `Rejected` is reported, not loosened. The b2 templates are not rerun on the built source (j3, a probe, and the family).
