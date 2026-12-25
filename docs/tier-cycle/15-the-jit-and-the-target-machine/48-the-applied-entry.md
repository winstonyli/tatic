### The applied entry (2026-12-21)

The question: the design of `docs/superpowers/specs/2026-12-21-applied-entry-design.md` compiles a term for a call
of `n` arguments from the term itself or from the call closed over its arguments, the applied term. Which terms
should take which source, and what does a recursive function's own name as a value
(`docs/superpowers/specs/2026-12-19-self-ref-design.md`) cost and take once the applied term exists? Nothing here
is built: every number is from a probe in the test harness, reverted after its run. The measurements before these
are in "The fold step (2026-12-11)" (e2, g3, i3).

- **One source or two: where the count is the term's own, the applied term changes no module of a lambda chain and
  every module of a compiled root `Rec`**
  (j survey, 2026-12-21; run `2026-12-21-j-probes`, `docs/runs/2026-12-21/scripts/j_ed.py`, `j_prep.py`, `j_run.sh`
  and `j_tab.py`, rows in `docs/runs/2026-12-21/j2_modules.tsv`). The applied term is built in the store, as the
  constructor would build it; it equals the parsed wrapper for all 1918 terms of the typed family. A term's own
  count is what the reading takes (`shape.rs#peel`: the leading lambdas, or a root `Rec`'s binders); it is the
  least typed count for 1481 terms (1302 lambda chains, 179 root `Rec`s) and differs for 437. Of the 1302 chains
  1189 compile, as written and applied, to the same WAT with the same gate work; for 335 of them the applied
  source adds a checked trace where there was none. Of the 179 root `Rec`s 154 compile both ways and none to the
  same module: the `Rec` becomes a nested one, with bytes 1.15 times at the median (1.02 to 1.32) and gate work
  1.37 times (1.01 to 4.30), every verdict unchanged. Where the counts differ, 50 terms compile as written and 397
  applied, all `Accepted`.
- **No corpus term is declined by the applied term's size** (same run, `docs/runs/2026-12-21/j1_sizes.tsv`: the
  family, the 41 census builders, the 1806 terms of `docs/runs/2026-12-11/census-fr.tsv` and the 4391 templates).
  The applied term adds 3n nodes to the tree. Two census rows (one fixture in both corpora, by name and size) have more than 4096 distinct nodes and
  are `Accepted` from either source (at the same gate work as this probe read it; the spike below builds another
  module for it, at more); one term, a tree of exactly 16384, is 16387 applied, three
  over the compiler's limit, compiles from its specialised form and is `NotCovered` at the gate's budget as it is
  written (`docs/runs/2026-12-21/j1_big.txt`). No root `Rec` of a corpus sits within three nodes of the compiler's limit, where the wrapper alone
  would decline it (an inference from the sizes, not a run). The fuzzers' terms and the hand-built unit tests were
  not sized.
- **The 86 recorded b2 templates do not need the second attempt once applied** (same run,
  `docs/runs/2026-12-21/j3_b2.tsv`): 82 are typed and `Accepted` at their least typed count with the second
  attempt and without it, the 30 that z1 took among them; 4 are not typed at any count.
- **Instructions of the compile stage: two sources 0.92 of today's, one source 1.06** (run `2026-12-21-j-counts`,
  `docs/runs/2026-12-21/scripts/j_count.sh` and `j_tab4.py`, counts in `docs/runs/2026-12-21/j4_counts.tsv`).
  `compile_specialised_why` alone over the family's 1918 terms, with no gate and no install, best of two batches of
  3 on CPU 4: today 11,151,769,255 (1393 compile); the applied term where the own count differs 10,388,548,768
  (1740 compile); the applied term always 11,682,394,309 (1740); the second arm with the second attempt removed
  10,349,931,016. Those are whole-process counts (ratios 0.93 and 1.05); generating and parsing the terms is 1.66 to 1.68 G of
  each, and the ratios in the title are net of it. Batches of a compile arm differ by at most 0.4%; the parse-only
  arm's two batches differed by 3.1% on one exe.
  The gate's work on the 347 more terms that compile is not in these counts, and the split of the one-source arm's
  extra between chains and root `Rec`s was not measured. A count, not a time.
- **With the own-name spike the family's `Accepted` go from 1737 to 1814, by a retry, by a syntactic test or by
  wrapping every term alike** (k survey, 2026-12-21; run `2026-12-21-k-survey-k1`, in a worktree with
  `docs/superpowers/spikes/2026-12-21-k1-self-ref-on-main.patch` applied; `docs/runs/2026-12-21/scripts/k_ed.py`,
  `k_run.sh`, `k_tab.py` and `k_tab2.py`, rows in `docs/runs/2026-12-21/k1_arms.tsv`). Two arms were run, each
  term as written (1440 `Accepted`) and applied at its least typed count (1814); the others are composed from
  them. The applied term only where the least typed count differs from the binders written: 1804, with 23 root `Rec`s left at `OwnName`. Those 23 tried
  applied as well: 1814 (10 more `Accepted`, 8 a call cycle, 4 `Width`, 1 `CmpValue`), which differs from the
  all-applied arm on one term's cause. What is left of the all-applied arm's 104: 47 `NotCovered` at a call cycle
  and 3 at the work budget, 27 `CmpValue`, 21 `Width`, 6 `ShortRec`. No term `Accepted` on main is lost in any arm.
  The second attempt was in place in these arms. A test over the source, "the root `Rec`'s name occurs other than
  as the head of a call of all its binders, or under an inner binder, a `let` body included", marks all 26 root
  `Rec`s the spike declines at their name and 5 others, 4 `Accepted` either way and 1 `ShortRec` as written and a call cycle applied (1814
  again); it was fitted on this family, its first form missing one term, and has no held-out check.
- **Recursion through the name runs out of Wasm stack between 8000 and 10000 deep, a quarter of an exact self
  call's depth, and the engine then answers a trap where the interpreter answers** (runs `2026-12-21-k-survey-k3depth`
  and `2026-12-21-k-survey-k3bisect`, `docs/runs/2026-12-21/scripts/k3_run.sh`, lines in
  `docs/runs/2026-12-21/k3_depth.txt`; the terms are `docs/runs/2026-12-21/k3_terms.txt`, their compile rows
  `docs/runs/2026-12-21/k3_compile.tsv`, all on the spike's tree). Three hand-written terms whose `Rec` answers a closure that calls the name
  are `Accepted` with a self reference and install. Each answers at depth 8000 and traps (`StackOverflow`) at
  10000, in tail position too: a call through the name is a table call, never the loop. An exact self call not in
  tail position answers at 30000 and traps at 40000; one in tail position answers at 10^6. `eval`, on the probe's
  256 MB thread, answers all three at 10^5 and the one bisected at 600000, where it dies at 800000. An installed term's trap is returned as its answer
  (`jit.rs#invoke`); the samples are at most 12 deep, so the install cannot see it. How many of the family's
  `Accepted` terms hold a self reference was not counted, and the heap growth the design warns of was not tested.
  Of the other shapes tried (the name let-bound, chosen by an `if`, or passed to a function that calls it back)
  none compiles with a self reference: each is contracted away by the specialiser or is a call cycle.
- **One source, spiked: 29 tests fail and no verdict or answer moves** (2026-12-21; run `2026-12-21-osspike-suite3`,
  the patch `docs/runs/2026-12-21/patches/one_source.patch` on 27702638, a throwaway worktree; failures and their
  classes in `docs/runs/2026-12-21/os_failures.txt`). The whole suite less its ignored tests: 28 of the library's
  tests and one of `golden_wat` fail, the fuzzers pass, the 41 pinned verdicts and installs are unchanged (run
  `2026-12-21-osspike-dump`); the typed family was not rerun. Ten failures pin a term compiled as written or the
  `specialised` statistic. Three tests pin data: three `_specialised.wat` goldens, 15 rows of the census work
  golden (the 14 root `Rec`s and the oversized term) and five `single_entry` rows. Sixteen edit or read the entry's
  code: 14 on a root `Rec`, whose body is now a nested function under an entry that is its arguments and one direct
  `call` (no table, no allocation; a tail loop keeps its `loop` and `br`), and 2 on the oversized census term, whose
  module gains a function (126152 to 126222 bytes of WAT, the gate's build work 17277 to 26224); its applied form is
  over the checker's node limit, so it is compiled unspecialised (an inference from the module, not traced). Giving those tests the written module clears the 14 only with today's
  driver kept beside the new one (`docs/runs/2026-12-21/patches/one_source_p2_written_module.patch`, run
  `2026-12-21-osspike-p2b`; `try_compile` alone leaves two more failing). Following the engine was tried on the loop
  form's tests: 26 lines added and 9 removed, the 54 mutants rejected at their recorded layers
  (`docs/runs/2026-12-21/patches/one_source_p1_loop_form.patch`, run `2026-12-21-osspike-p1b`); the other families
  were not converted.
- **The wrapper costs a root `Rec` 7 to 12 instructions a call** (runs `2026-12-21-q3-os-icount`,
  `2026-12-21-q3-os-icount3` and `2026-12-21-q3-os-timed2`; `docs/runs/2026-12-21/q3_time.rs.txt`,
  `docs/runs/2026-12-21/scripts/q3_timed_ab.sh` and `q3_icount_all.sh`; rows in `docs/runs/2026-12-21/q3_icount.tsv`,
  `q3_icount_n3.tsv` and `q3_timed.tsv`). Instructions per `JitEngine::apply` of an installed term, today against
  the spike: factorial 901 and 913, gcd 1891 and 1902, a two-argument tail loop 6554 and 6561 (medians of 6); fib's difference
  is inside its noise. Timed once, arms interleaved, 16 rounds an arm on a machine at 22 to 27% load with the timing core not
  checked quiet: factorial 1.014 of today's at the best round and 1.032 at the median, fib, gcd and the loop between
  0.98 and 1.00; the two lambda-chain controls, whose code is identical, read 0.99 to 1.01, so only factorial's median
  stands out, and narrowly. The install of a root `Rec` takes 12 to 17 M more instructions (fib unresolved).
- **The 77 terms the own-name spike adds are the 77 that hold a self reference** (run `2026-12-21-q5m-k1`,
  `docs/runs/2026-12-21/scripts/q5_ed.py` and `q5_tab.py`, rows in `docs/runs/2026-12-21/q5_selfref.tsv`): of the 1814 `Accepted`
  with every term applied, 77 modules hold one (63 lambda roots, 14 `Rec` roots; in one function for 68, two for 9)
  and none of the 1737 `Accepted` without the spike does.
- **A loop that calls a capturing self-referencing function grows the heap by 8 to 112 bytes an iteration, and two
  of five such terms trap at their third wrap of the allocation pointer** (runs `2026-12-21-q5m-gridA`,
  `2026-12-21-q5m-wrap` and `2026-12-21-q5m-edge`; terms in `docs/runs/2026-12-21/q5_terms.txt`, rows in
  `docs/runs/2026-12-21/q5_gridA.tsv`, `q5_wrap.tsv` and `q5_edge.tsv`). Each term is an exact tail loop with one
  such call an iteration (one term has two), `Accepted` with a self reference: 32 or 56 bytes a call, and 8 for the
  term whose recursion is zero deep. The same loop over a capturing function with no self reference takes 8. The engine and `eval` agree at every point to 10^7 iterations; past that
  the answers were checked against a closed form. The memory reaches its 65536 pages (by 10^8 iterations for the two largest terms), the
  32-bit pointer wraps and the loop goes on with right answers; the terms of 56 and 112 bytes an iteration
  then trap (`MemoryOutOfBounds`) at 230,087,534 and 115,043,767 iterations, the third wrap, and the engine
  answers the trap. Both are explained below: a wrong answer on the unpatched tree, then the cause (`PARKED.md`, "Allocator bounds and the 32-bit allocation pointer").
- **Deleting the support for an entry that is a `Rec` would delete about three lines** (a reading, nothing run):
  `shape.rs#peel`'s `Rec` case and the function's own-name flag serve every nested `Rec` as well. Ten plain WAT
  goldens and 9 of the 21 rows of `tests/golden/gate_work_shape.txt` are root `Rec`s compiled by `try_compile`.
- **What the engine does at a trap, as read** (nothing run): `jit.rs#invoke` turns every error of the call into
  `EvalError::Trap`, which `apply` answers with no rerun; the engine was wasmtime 42.0.1's default, a 512 KiB Wasm
  stack (now sized, last bullet); no test drives a deep recursion that is not a tail loop.
- **An installed term answers wrongly, with no trap, once the allocation pointer wraps** (2026-12-21, on 57e207c1
  with no patch; runs `2026-12-21-wrapmain-build` and `2026-12-21-wrapmain-wrap`; term 4 of
  `docs/runs/2026-12-21/t5m_terms.txt`, rows in `docs/runs/2026-12-21/t5m_wrap.tsv`, the probe
  `docs/runs/2026-12-21/t5m.rs.txt`, `docs/runs/2026-12-21/scripts/t5m_run.sh` and `t5m_check.py`). The term is a
  tail loop that carries a capturing closure made before the loop, the first record allocated, and a fresh
  capturing closure each iteration, 8 bytes. `JitEngine::apply` installs it and agrees with `eval` at 10 and 11
  iterations (not recorded) and with the closed form at 536,870,000. After 2^29 - 1 iterations the pointer is exactly
  2^32, so the next record lands on address 0, over the first closure's capture, and that iteration's call of it
  and every later one read the new value (a model inferred from the answers; the memory was not dumped): at 600,000,000
  iterations the engine answers 686107829677969920 where the closed form is 720000001199999999, and that model gives
  the wrong value exactly at the three points past the wrap. `eval` was not run there (too slow).
- **Why two wraps pass and the third traps: a record that straddles 2^32 traps at its store, and a wrap passes only
  when the allocations so far end exactly there** (spike tree; runs `2026-12-21-wrap3-build`, `2026-12-21-wrap3-points`
  and `2026-12-21-wrap3-held`; `docs/runs/2026-12-21/scripts/t5_predict.py`, `t5_points.sh`, `t5_hp0.sh` and
  `t5_held.sh`; rows in `docs/runs/2026-12-21/t5_points.txt` (terms `t5_points_terms.txt`) and `t5_held.txt` (a control that
  traps; terms `t5_terms.txt`), the module `t5_term0.wat.txt`, the probe `docs/runs/2026-12-21/patches/t5_probe_edits.patch`). `print.rs#emit_allocator`
  adds the size to the 32-bit pointer with no test for a wrap, and `lower_wat.rs#push_closure_env` stores each
  slot at the record's base plus an offset, which is past the memory for a record that crosses 2^32. The term of 56
  bytes an iteration allocates 8, 24 and 24: its first two wraps fall on a record's end and the third inside a
  record. The model, fitted to those rows, then gave the trapping iteration exactly for three terms not run before
  (80, 224 and 248 bytes an iteration: at the first, second and third wrap), and for four preset pointer values (output not kept).
- **The pinned typed family keeps every outcome with each term compiled at its own count** (runs
  `2026-12-21-osfam-control` and `2026-12-21-osfam-spike`, `docs/runs/2026-12-21/scripts/t4_family.sh`, per-term
  outcomes in `docs/runs/2026-12-21/t4_family_spike.tsv`, identical for both runs): the one-source spike and today's
  tree give the same outcome for all 1918 terms, 1390 `Accepted`. The pinned test compiles each term at the count
  it writes, so it does not exercise the engine's count, the least typed count of the j survey or the second
  attempt.
- **The engine's Wasm stack limit follows the thread that builds it** (decision s1, 2026-12-21; `jit.rs#JitEngine::new`,
  tests in `crates/tatic/src/jit/stack_tests.rs`; runs `2026-12-21-s1-red2`, `2026-12-21-s1-green`,
  `2026-12-21-s1fix-red`, `2026-12-21-s1fix-full-tatic` and `2026-12-21-s1land-suite`). The limit is half the
  thread's remaining stack and at least wasmtime's 512 KiB, so the depths above are those of an engine built with
  little room. On a `CHECK_STACK` thread an exact self call that is not a tail call answers at 8,126,464 deep and
  traps at 8,388,608 (one probe, about 16 bytes a level; other shapes not measured), and a diverging one traps
  after about 1.4 s. `apply` from a thread with less room than the limit answers a trap before anything is cached
  or run, compiled or not (until decision l1, which interprets that call: the last bullet); an engine at the 512 KiB floor counts every thread as having room.
- **Recursion through a name reaches a million levels on a `CHECK_STACK` thread** (v3, 2026-12-21; 09cb2603 plus the own-name spike,
  `docs/superpowers/spikes/2026-12-21-k1-self-ref-on-main.patch`, run `2026-12-21-v3-namerec-depth2`, raw `docs/runs/2026-12-21/v3_depth_out.txt`, probe
  `docs/runs/2026-12-21/patches/v3_depth_probe.patch`, script `docs/runs/2026-12-21/scripts/v3_run.sh`; a coarse grid,
  two bisection steps). The three name-recursion terms answer at 1,000,000 deep and trap at 3,250,000 (41 to 134
  bytes a level), the exact self call answers at 7,750,000 and traps at 10,000,000; with the engine built on a 2 MiB
  thread the same terms answer at 10,000 and 55,000 and trap at 32,500 and 77,500. Every compiled answer matched its
  closed form and every compiled failure was a trap. `eval` on the same thread answers the three non-tail terms at
  550,000 and overflows its stack (an abort) at 775,000, so compiled code answered 1.8 times as deep through a name
  and 14 times on the self call as `eval`'s deepest answer (at least 1.3 and 10 times). One term is the other way: its recursion is a tail call in an inner lambda, which
  `eval` runs at 10^8 deep and the compiled code traps on at 3,250,000 (bisected to 2,125,000 and explained in "A tail
  call through a closure value takes a frame", below).
- **The room check costs 50 to 58 instructions an `apply`, about 3% of a call** (v4, 2026-12-21; retired instructions,
  six runs a cell on CPU 4, the difference of 5e6 and 1e6 calls, `docs/runs/2026-12-21/v4_roomcost_table.txt`, probe
  `docs/runs/2026-12-21/v4_roomcost.rs.txt`, scripts `docs/runs/2026-12-21/scripts/v4_ic.ps1` and `v4_tab.py`). An
  `apply` of `(lam (y) (add y 1))` is 1663 instructions on an engine above the floor and 1605 on one at the floor
  (factorial of 10: 1907 and 1851); the same exe counted twice differs by 2 (7.6 in one cell). Comparing with the
  kernel's cached per-thread floor (`docs/runs/2026-12-21/patches/v4_cheap_room_form.patch`, not applied) saves 27 of
  them and would need a `tatic_kernel` path in `jit.rs`, which `one_prover_check` refuses: not taken. Not timed: the
  timed run was refused on a busy machine (`2026-12-21-roomcost-timed`).
- **A memory cap of 65535 pages turns the wrap into a trap** (v1, 2026-12-21; runs `2026-12-21-memcap-*`, tables
  `docs/runs/2026-12-21/v1_memcap_*.tsv`, probe `docs/runs/2026-12-21/v1_t5m_probe.rs.txt`, scripts
  `docs/runs/2026-12-21/scripts/v1_matrix.sh` and `v1_check.py`; nothing built into the tree). Three placements were
  run, each a patch under `docs/runs/2026-12-21/patches/`: the declared maximum `(memory 1 65535)` in
  `print.rs#emit_allocator` (`v1_memcap_a_declared_max.patch`; trusted header text, five WAT goldens move), a
  wasmtime `StoreLimits` on the engine's store (`v1_memcap_b_store_limits.patch`) and a wasmtime `Config`
  reservation with `memory_may_move(false)` (`v1_memcap_c_config.patch`); the last two change no module text and bind
  only `JitEngine`'s engine. Under each, the wrong-answer term answers rightly up to 536,862,719 iterations (its
  records end exactly at the cap) and traps from 536,862,720, where the unpatched tree answered rightly to 536,870,000
  (`docs/runs/2026-12-21/t5m_wrap.tsv`) and wrongly from 2^29; a term with 16-byte records answers at 268,431,359 and traps at 268,431,360, where its last
  record straddles the cap. No wrong value appeared. The cap must be below 65536 pages: at 65536 `memory.size * 65536`
  reads 0 as an `i32`, every later allocation attempts a grow that fails unnoticed, and the pointer runs on. Why the
  cap suffices (read from the code, not proved): `lower_wat.rs#push_closure_env` is the one caller of `$alloc` and
  stores every slot, a store's address is a 33-bit sum that traps past the memory, so a record whose end passes the
  memory traps at its last store, and the pointer never passes 4,294,901,760 after a completed record. The three
  straddle terms of the t5 survey were rerun on the built allocator (b3, below).
- **The options for the wrap, surveyed** (2026-12-21, read-only; a Sonnet survey and its fact-check, no builds).
  A check of `memory.grow`'s result alone is not a fix: it traps every allocation of a cached instance whose memory
  reached 65536 pages in an earlier call, since the pointer is reset and the memory is not. A wrap test in `$alloc`
  (trap when the sum is below the base) is a fix alone, at about 5 executed instructions on a fast path of 16.
  The declared maximum plus the grow check keeps the fast path as it is and makes a refused grow trap at the
  allocation; a compare of the remaining space in place of the sum (not built, not run) would also hold for any
  size, at about 2 more instructions, which no caller needs: a record is 8 bytes a capture and a tree has at most
  16384 nodes, so it is under 2^17 bytes (read from the code). A 64-bit pointer or memory64 rewrites six rows and every golden and still needs the grow
  check; a bound in the abstract memory adds nothing while the statement has no memory laws; releasing at a loop's
  back-edge and rerunning in the interpreter change which loops finish, not whether a wrap is caught. The gate reads
  none of the allocator's body (`gate.rs#header_check` compares the header as text), so every other in-module option is one
  edit of `emit_allocator` and the same five goldens. The decision is the user's (`PARKED.md`, "Allocator bounds and
  the 32-bit allocation pointer").
- **The applied entry is built** (2026-12-21; `docs/superpowers/specs/2026-12-21-applied-entry-design.md`, commits
  966f0904, 87b85bdb, 41b082bc and 37a987e0). The engine compiles `spec_check::applied(h, n)` for every call and caches
  every outcome at `(h, n)`. Task 3's goldens moved in runs `2026-12-21-applied-t3-gw` (the three root-`Rec` WAT files),
  `2026-12-21-applied-t3-cgw` (the census work rows), `2026-12-21-applied-t3-rows` (`BASELINE` and `MEMBERSHIP`) and
  `2026-12-21-applied-t3-typed` (the typed family), and its whole suite passed in `2026-12-21-applied-t3-suite` (450
  tests, 7 binaries). With z1's second attempt and e3's skip deleted (Task 4), the typed family and the whole suite
  passed against Task 3's golden unchanged in `2026-12-21-applied-t4-check` (451 tests, 8 binaries), so neither took a
  verdict. The release-only test `a_trace_the_checker_rejects_falls_back_to_h_and_is_counted_in_release`, built but not
  run since the driver changed, passes against the applied source (run `2026-12-22-x2-release-one`: 1 passed, 440
  filtered; the whole release lib suite in `2026-12-22-x2-release-lib`: 426 passed, 0 failed, 15 ignored). The own-name design (`docs/superpowers/specs/2026-12-19-self-ref-design.md`) needs no entry rule.
- **A tail call through a closure value takes a frame** (x4, 2026-12-22, on 5791f271; runs `2026-12-22-x4-grid-nospike2`,
  `2026-12-22-x4-grid-spike` and `2026-12-22-x4-eval1e8`, table `docs/runs/2026-12-22/x4_result_table.txt`, terms
  `docs/runs/2026-12-22/x4_terms.tsv`, probe `docs/runs/2026-12-22/patches/x4_probe.patch`, driver
  `docs/runs/2026-12-22/scripts/x4_run.sh`; the bisected depths are in `docs/runs/2026-12-22/x4_bisect.txt`, from
  `docs/runs/2026-12-22/scripts/x4_bisect.sh`, twelve runs under a minute with no run row). The tail-call term of
  "Recursion through a name reaches a million levels" (`t9`), which `eval` runs at 10^8 and the compiled code traps
  on, ends its inner lambda with a `call_indirect` whose table holds that lambda's own position
  (`docs/runs/2026-12-22/x4_wat_spike_t9.txt`). `statement.rs#call_cycle` leaves a self-edge out, so the gate accepts
  it; `lower_wat.rs#loop_form` rewrites a tail `Call` of the function itself and nothing else, and the machine has no
  tail-call instruction; `eval` loops on every application in tail position. That term compiles only with the
  own-name spike. On the tree as it is, a continuation-passing loop has the same shape (`t2` of the terms file, WAT
  in `docs/runs/2026-12-22/x4_wat_t2.txt`): compiled it answers at 2,792,968 deep and traps at 2,828,125, about 48
  bytes a level (the own-name term: 2,089,843 and 2,125,000, about 64; neither frame size explained further), where
  `eval` answers at 10^7 (its 10^8 run died at the wrapper's 12 GB cap, by inference). Five shapes run at 10^8 both
  ways, each a `loop`: an exact tail self call, one under an applied inner lambda, one returning a closure, a
  curried one, one with a let-bound lambda in the argument. Mutual recursion through parameters is declined at the
  entry (the result table's line; no raw output saved). So the class is a tail call through a closure whose table holds the caller; a chain with no self-edge is
  bounded by the module's size (`PARKED.md`, "A proved tail call"). Such loops also allocate at each level, so with
  no frames they would stop at the 4 GiB memory instead (about 2.7e8 levels at 16 bytes). Options, none built at the time (the guard by class was built later: the bullet "The guard by class in the tree"): guard the tail `call_indirect` with a test
  of the index against the function's own and loop on it (no new instruction; a new rule in the gate's walk, and
  the index test needs rows not checked for); a `return_call_indirect` row for the tail closure call alone, keeping
  the loop (not priced; as a replacement of the loop it costs 1.5 ns against 0.25 ns an iteration, the loop-form
  spec's figure); state the bound; rerun in the interpreter on a stack trap. Its cost once built is parked as `PARKED.md`, "The guard by class costs a
  table for each guarded owner and 8 to 29% of the gate's work".
- **The 86 recorded templates give the same outcome with the second attempt present and deleted** (x5, 2026-12-22;
  runs `2026-12-22-x5-templates-built2` on 5791f271 and `2026-12-22-x5-templates-control` on 41b082bc, tables
  `docs/runs/2026-12-22/x5_templates_5791f271.tsv` and `docs/runs/2026-12-22/x5_templates_41b082bc.tsv`, probe
  `docs/runs/2026-12-22/patches/x5_probe.patch`, driver `docs/runs/2026-12-22/scripts/x5_run.sh`). Each template of
  `docs/runs/2026-12-21/b2_templates.tsv` was compiled at its least typed count (its own count when typed at none)
  and gated: 86 `Accepted` on both commits, the two tables identical in verdict, arity, count and gate work. Counted at
  41b082bc with e3's skip in place (z3; runs `2026-12-22-z3-templates` and `2026-12-22-z3-typed-family2`, counters
  `docs/runs/2026-12-22/patches/z3_counters.patch`, raw `docs/runs/2026-12-22/z3_templates_out.txt` and
  `docs/runs/2026-12-22/z3_typed_out.txt`): the second attempt never started, on the 86 templates (6 reached
  `compile_expanded`, each compiled at the first attempt) or on the typed family (324 of 1918 terms reached it, in 496
  entries; 69 first attempts declined, all at `OwnName` or `CmpValue`: the skip fired 69 times and the second attempt
  0; d2's 76 was counted on the earlier tree, which compiled the term itself: joined term by term
  (`docs/runs/2026-12-22/scripts/b2_join.py`), 30 terms carry 54 events that agree in count and cause, and 22 events in
  17 other terms become 15 here; that the cause is `applied(h, n)` is shown by compiling `h` itself at 41b082bc with the skip
  off, which gives the older run's attempts for all 1918 terms and differs from the applied term on those 17 (c2, run
  `2026-12-23-c2-matrix`, `docs/runs/2026-12-23/c2_matrix_an_out.txt`; sources match row for row, `c2_ident_out.txt`). Four are typed at no count and are `Accepted` by the gate here; the engine declines them as
  ill-typed. Only the compile and the gate were run, not the engine's install.
- **The allocator tests the remaining space** (w1, 2026-12-22, decision w1; `print.rs#emit_allocator` declares
  `(memory 1 65535)`, compares the request with `memory.size * 65536 - $hp` and traps (`unreachable`) when
  `memory.grow` answers -1; five WAT goldens move, only the memory line and the allocator body). It holds for any
  `u32` request because `$hp <= memory bytes <= 65535 * 65536 < 2^32`, so the space left never wraps and the sum
  `$hp + n` is formed only after the test. The boundary tests (`jit/lower_wat/templates.rs`) were written first. RED
  on the old allocator (run `2026-12-22-w1-red`, 3 failed of 6): a refused grow (the old text handed out a block past
  the end), `alloc(2^32 - 1)` (it returned 0; that it grew to 4 GiB is inferred), and the edge test (at `hp` = cap, `alloc(1)` grew a
  further page instead of trapping). GREEN on the new text (`2026-12-22-w1-green`, 6 of 6, 0.27 s, peak commit
  4358 MB with the build; the edge test commits 4 GiB, so it is ignored: run on any change to `emit_allocator`):
  `hp` = cap - 8: `alloc(8)` returns cap - 8 and leaves `hp` = cap; `alloc(1)` then traps; `hp` = cap - 8,
  `alloc(16)` traps and `alloc(2^32 - 1)` traps, `hp` unchanged each time; on a 1-page memory `alloc(100000)` returns 0
  and leaves 2 pages, `alloc(0)` returns `hp`, an exact fit at 65536 - 8 does not grow and one more byte grows exactly
  one page; a store limiter of 2 pages makes the second `alloc(100000)` trap with `hp` unchanged. At term level
  (`jit/memory_cap_tests.rs`, ignored, run `2026-12-22-w1-term`, 2 of 2, 38.9 s, peak commit 4422 MB): term 4 of
  `docs/runs/2026-12-21/t5m_terms.txt` answers 576443159177871359 at 536,862,719 and is `Err(Trap)` at 536,862,720 and
  at 2^29 (where the old text answered wrongly); term 5 answers its closed form at 268,431,359 and traps at
  268,431,360; a small call on the same engine answers rightly after each trap (the cached instance holds 65535
  pages and `hp` is reset). Whole suite `cargo test -p tatic -p tatic-wasm` (run `2026-12-22-w1-suite`): 534 passed, 0
  failed, the census and work goldens unmoved. Executed instructions on a call that does not grow, counted from the
  text: 16 before, 18 now (retired count +2: b4, below). Still open: the instance claim is tested, not proved, and the abstract memory has no bound
  (`PARKED.md`, "Allocator bounds and the 32-bit allocation pointer").
- **The guarded loop needs a rule in the trusted source reading; a tail-call print probably needs none** (y1
  spike, 2026-12-22, on 4fade830, nothing kept; prototype `docs/runs/2026-12-22/patches/y1_proto.patch`, probe
  `docs/runs/2026-12-22/patches/y1_probe.patch`, results `docs/runs/2026-12-22/y1_result_table.txt`, runs
  `2026-12-22-y1-tests` and `2026-12-22-y1-b2`). The prototype lowers a tail closure call whose class holds the
  caller to `if (index == own) { Call(own) } else { call_indirect }`, with the environment half and the arguments
  held in scratch slots, and the unchanged loop form turns the `Call(own)` into sets and a `br`
  (`docs/runs/2026-12-22/y1_wat_t2.txt`). With the lowering alone the gate answers `Rejected(Walk, "body/then/then:
  the branch conditions differ")`: the walk compares branch conditions term for term and has no rule that reads a
  path condition (that the kernel could not derive one is an inference, not tried). With about 25 lines in
  `crates/tatic-wasm/src/machine/source.rs` and one call in `gate.rs#source_fn`, reading such a call as "the index is
  own: call own; else the dispatch chain", the continuation-passing term is `Accepted` (walk, statement and kernel
  unchanged). That reading states by hand what the kernel derived before by evaluating the chain: at the own index the
  chain is the call of own, true because a class's members are distinct and own is one of them. Costs measured on
  that term: 13 to 25 instructions a level (counted from `docs/runs/2026-12-22/x4_wat_t2.txt` and the prototype's WAT), gate
  work 57,064 to 70,043 (`docs/runs/2026-12-22/y1_gate_work_t2.txt`).
  Eight mutants of the guard are each rejected, seven by the walk and one by the pairing
  (`docs/runs/2026-12-22/y1_mutants.txt`); a reading that marks a call whose class lacks own, with the lowering wrong the
  same way, was not tested. Unchanged with the prototype: the 4 WAT golden tests, the lib suite (426
  passed, 15 ignored not run) and the WAT and verdict of the 86 templates (`docs/runs/2026-12-22/y1_b2_proto.tsv` against
  `docs/runs/2026-12-22/y1_b2_control.tsv`); the typed family, the work goldens, tatic-wasm's tests, nested
  and wider calls and `JitEngine::apply` were run later (a2, below). The other route: the same term's WAT with its two `call_indirect` hand-edited to
  `return_call_indirect` (`docs/runs/2026-12-22/y1_t2_return_call.wat.txt`) answers rightly to 10^8 in a default
  wasmtime 42 engine (`docs/runs/2026-12-22/y1_returncall_result.txt`). As a printer rule for a `CallIndirect` in
  tail position it reopens decision i1's "the printer has no position rule"; the rule was written and measured later
  (a1, below). The user chose the guard by class (decision f1, 2026-12-23: the bullet "The guard by class in the
  tree").
- **The three straddle terms trap at the cap and answer rightly below it** (b3, 2026-12-22, on b417adcc with the own-name
  spike `docs/superpowers/spikes/2026-12-21-k1-self-ref-on-main.patch`, a plain wasmtime engine; runs `2026-12-22-b3-points`
  and `2026-12-22-b3-points2`, peak commit 4331 and 4330 MB; rows `docs/runs/2026-12-22/b3_points.txt` and `b3_points2.txt`, probe
  `docs/runs/2026-12-22/b3_t5m.rs.txt`, scripts `b3_points.sh`, `b3_points2.sh` and `b3_check.py` in
  `docs/runs/2026-12-22/scripts/`; terms `docs/runs/2026-12-21/t5_points_terms.txt`). Each term's last right depth,
  bisected, is the cap of 4,294,901,760 bytes over its bytes an iteration, rounded down: 53,686,272 at 80 bytes (the pointer
  ends exactly at the cap), 19,173,668 at 224 and 17,318,152 at 248; one deeper is `unreachable` at 65535 pages. The 10
  answers returned equal the closed form K d (d+1) / 2 and the other 45 runs trap, so no wrong value. The old allocator
  answered the 224 and 248-byte terms rightly to 38,347,922 and 51,955,249, at the second and third wrap
  (`docs/runs/2026-12-21/t5_points.txt`); those depths, and every depth past the cap, now trap.
- **The allocator's test costs 2 retired instructions an allocation** (b4, 2026-12-22, 4fade830 against b417adcc, one
  `JitEngine::apply` of a loop that allocates once an iteration, `icount.ps1` with 6 runs a cell on CPU 4, two batches, depths
  2, 8 and 20 million; runs `2026-12-22-b4-icount3`, `2026-12-22-b4b-icount` (a rerun; two more were not kept) and `2026-12-22-b4b-icount4`;
  tables `docs/runs/2026-12-22/b4_table.txt`, `b4_table_rerun.txt`, `b4b_table.txt`, `b4_grows.txt` and `b4_ctrl_table.txt`, probes `b4_alloc.rs.txt` and `b4b_alloc.rs.txt`, scripts
  `b4_build.sh`, `b4b_both.sh`, `b4_ic.ps1` and `b4_tab.py` in `docs/runs/2026-12-22/scripts/`, which name the session's scratch paths). The cost is the slope of
  the count over the depth, which drops start-up, compile and gate. With 8 bytes an iteration (term 4 of
  `docs/runs/2026-12-21/t5m_terms.txt`): 115.8 retired instructions an iteration before, 117.8 after, a difference of 1.98
  (1.95 to 2.12 over the batch pairings; 2.01 in a rerun, 1.93 by its medians), 1.7% of the iteration. With 16 bytes (term 5), which grows twice
  as often an allocation: 124.5 and 126.4, a difference of 1.94 (2.02 by medians). The difference does not move with the
  grows, so it is the path that does not grow, and a grow costs the same within a few thousand instructions (noise of about
  0.2 an iteration on each difference, over 8,195 iterations a grow). The text predicts 2 more wasm instructions; that the machine count is
  also 2 is not derived. Timed under load (c3, 2026-12-23: six quiet-machine requests refused at 43 to 77% load; runs
  `2026-12-23-c3-timed-6`, `-8` and `-10`, arms alternated; `docs/runs/2026-12-23/c3_analysis_run10.txt` and its two
  siblings, raw `c3_times_run10.txt`): the medians differ by +0.4 to +1.1%, the bests by -4.3 to +8.4% and the paired medians by -2.5 to
  +2.0%; the two halves of one arm differ by 2.5 to 15% on medians and an apply takes 110 to 780 ms, so no difference is
  detectable and a 1.7% one could not have been seen. Timed again at 21 to 38% load (e4, 2026-12-23, 4fade830 against
  254d0428, arm order swapped every repetition, `docs/runs/2026-12-23/scripts/e4_timed.sh`): three quiet-machine requests
  were refused with the timing core at 8 to 16% (runs `2026-12-23-e4-timed-1` to `-3`), and three runs under the total-load
  check alone (`2026-12-23-e4-timed-4` to `-6`, `e4_analysis_run4.txt` and its two siblings, raw `e4_times_run4.txt`) give
  medians that differ by -0.7 to +6.6%, bests by -1.8 to +5.5% and paired medians by -1.5 to +4.9%, with single pairs from
  -29 to +25% and the halves of one arm 1.5 to 15% apart on medians: again nothing detectable. The specialised `partial_application_loop` has no allocator,
  and its slope is 7.0 on both trees (run `2026-12-22-b4-icount2`).
- **Printed as a tail call, the closure call runs to 10^8 through the engine, and only tests guard the rule** (a1 spike,
  2026-12-23, on bd4aed64, nothing kept; `docs/runs/2026-12-23/patches/a1_spike.patch`; runs `2026-12-23-a1-cargotest2`,
  `2026-12-23-a1-typed`, `2026-12-23-a1-icount`, `2026-12-23-a1-icount2`, `2026-12-23-a1-trap` and `2026-12-23-a1-mutants`).
  The rule: a `CallIndirect` last in a body, or last in an arm of a last `If`, prints `return_call_indirect`; about 6 lines
  of `print.rs`, the `tail` parameter that 9052b150 deleted with its exhaustive 176-line test. The gate reads no printed
  body (`gate.rs#header_check` compares the scaffolding text alone), so its verdict and work cannot move and a wrong rule
  is not the gate's to catch. Through `JitEngine::apply` the continuation-passing term answers its closed form at 10, 10^6,
  3 million, 10^7 and 10^8, where the unchanged tree traps from 3 million (`docs/runs/2026-12-23/a1_jit_t2_depths.txt`);
  at 600 million it traps at the allocator's cap with 4428 MB committed and the engine answers afterwards
  (`a1_trap_t2.txt`), so the stack bound becomes the memory bound. wasmtime 42.0.1 has tail calls on by default and
  `jit.rs` does not turn them off. The suite is 535 passed, 0 failed once 10 WAT goldens change by a line each
  (`a1_goldens_numstat.txt`; the text count had said 8 or 9); the typed family passes and no work golden moves. Retired
  instructions a level through `apply`, a fresh process a run: 98 with the rule against 213 without (`a1_ic_slopes.txt`;
  the gap includes the unchanged tree's first touches of its stack pages, an inference). Two wrong rules were tried. Every
  `CallIndirect` printed as a tail call is valid wasm and fails 17 lib tests. The arms of an `If` that is not last, taken
  as tail, fail one fuzz seed and the spike's own unit test and nothing else in the lib suite (the golden and compile-fuzz
  tests were not run under it). One mechanism for both kinds of tail call loses: with a static tail call also printed
  `return_call` and the loop form off, the root's self loop is `Accepted` (`a1_t0_noloop.txt`) and costs 14.0
  instructions an iteration against the loop's 4.0 (`a1_ict0_slopes.txt`).
- **The guarded loop holds on the shapes and suites the first spike skipped, and its claim is not a conversion** (a2,
  2026-12-23, y1's prototype on bd4aed64, nothing kept; `docs/runs/2026-12-23/patches/a2_spike_switches.patch`, the
  variants in `a2_spike_variants.patch`; runs `2026-12-23-a2-test-whole`, `2026-12-23-a2-typed-family`,
  `2026-12-23-a2-icount` and `2026-12-23-a2-icount2`). The suite has 0 failed, the typed family passes and no work golden
  moves; how many pinned terms reach the guard was not counted. Nine more shapes (nested `If`s, three and four arguments,
  curried, a class of two with one caller, a static callee in the continuation; terms `docs/runs/2026-12-23/a2_terms_x4.tsv`
  and `a2_terms_extra.tsv`, rows `a2_r_item2.txt`, `a2_r_terms_proto.txt` and `a2_r_terms_control.txt`; one of them has
  the gate work of an x4 term and is probably that term) are `Accepted`, agree with `eval` to 1000 and with their closed
  forms at 10^6 and 10^7 (the file's `cf-DIFF` lines for n5 are the harness's wrong closed form: it is 3d), where the
  control traps at 10^6; their gate work rises 7 to 31%. Two continuations that call each other stay `NotCovered` (the
  cycle) and trap with the guard or without. Through `JitEngine::apply` the term answers to 10^8 (`a2_r_apply_t2.txt`).
  Retired instructions a level through `apply` (`a2_ic_table.txt`): 62, against the tail-call print's 98 above (two
  harnesses, one term); the control reads 216 there and 49.5 in a plain engine, a gap not explained. Marking every tail
  closure call whatever its class, in the reading and the lowering alike (`a2_r_mut_gate.txt`, `a2_r_mut2.txt`,
  `a2_r_mut_q5.txt`, `a2_r_anyclass_apply.txt`): `Accepted` on two terms whose wasm wasmtime then refuses (an `i32` passed
  to an `i64` parameter, inferred; the shape check counts words), so the engine interprets them; `Accepted` with right values on a
  term whose owner is outside the class, where the guard is dead. A then-arm that calls another function is rejected by
  the pairing or the shape check, or `NotCovered` for a cycle, in every case tried (`a2_r_mut_q1.txt`). No accepted wrong value was built; a static
  callee with the closure's signature was not tried. The claim itself, `(index == own) (call own) chain = chain`, is not a
  conversion with the index free even at one bit and one member, holds at every literal index up to 8 bits
  when own is a member, and fails in the one case tried where it is not (`a2_r_lemma.txt`). Variants (`a2_r_variants.txt`): without the scratch slots the walk rejects it
  and no instruction is saved; an `i32.eq` row is `Accepted`, takes 5.3% off the gate work and 3.0 instructions off a
  level, and trusts that an `i32` word is zero-extended (suites not run with it).
- **Other routes for the tail closure call, surveyed** (2026-12-23, read-only, nothing built; notes and URLs
  `docs/runs/2026-12-23/an_notes.txt`). Unbuilt and alive when surveyed: (1) the guard by class, not by position: the source reads a
  class that holds own as own first, then the chain over the rest; the lowering guards every such site, its table is the
  class less own, and the pairing compares against that. It drops the prototype's flag and its walk for tail position; a
  guarded site that is not a tail is a non-tail `If`, which doubles the continuation, and each owner gets its own table,
  toward the table cap (built since, in the bullet "The guard by class is built"; the continuation did not double). (2) A proved tail constructor
  (`PARKED.md`, "A proved tail call", narrowed to closure calls): the printed text would be the proved form and a
  misplaced mark would fail the gate; the kernel's conversion has no eta (`tatic-kernel` `reduce.rs`), and the machine has
  no stack depth, so it proves nothing more about values: what it adds is a checked tail position, at about 800 lines and a twelfth
  constructor by the earlier spike; it reopens decision i1. (3) A larger stack: the engine takes half the thread's
  remaining stack at about 48 bytes a level, so 10^7 levels want a thread of about 1 GiB; nothing trusted changes, it
  reaches calls that are not tails and mutual chains, and it is never a loop. Dead: a rewrite of the term (the
  specialiser's steps are replayed by `spec_check`, not the kernel, and this term's class has two members, which needs a
  first-order encoding of closures the term language has no data for); a class of own alone (neither affected term has
  one); a trampoline (the proved tail call with more machinery); the dispatch as an `If` chain (needs a trap row and breaks
  the pairing); declining such terms to `eval` (it answers 10^7 and dies at a 12 GB cap at 10^8). Elsewhere, as fetched
  and not checked again: CompCert proves a tail-call pass and CakeML a tail-recursion transformation, wasm_of_ocaml and Guile Hoot emit them
  unproved, and the tail-call typing rule lets a misplaced `return_call_indirect` validate, as the spike saw.
- **The guard by class is built: no flag and no walk, and it guards the sites that are not tails too** (e2 spike,
  2026-12-23, on d7b07d0f, nothing kept; `docs/runs/2026-12-23/patches/e2_d2_clean.patch`, with the probe in
  `e2_spike.patch` and the mutant switches in `e2_d2_with_switches.patch`; runs `2026-12-23-e2-terms-ctl`,
  `2026-12-23-e2-terms-d1`, `2026-12-23-e2-terms-d2`, `2026-12-23-e2-apply-d2`, `2026-12-23-e2-suite-d2`,
  `2026-12-23-e2-typed-d2`, `2026-12-23-e2-mut2`, `2026-12-23-e2-mut3`, `2026-12-23-e2-icount` and
  `2026-12-23-e2-icount2b`; the guarded loop it is compared with is a2's switch patch with its switches off, not a clean
  build). The trusted change is three edits, 12 code lines added and 4 removed in 3 files of 2 crates
  (`docs/runs/2026-12-23/e2_count_out.txt`), against about 23 and 4 for the guarded loop (estimated from a2's patch):
  `Dispatch::without` in tatic-wasm's `machine.rs`; `SEnv::call_dyn` (`machine/statement.rs`) reads a class that holds
  own as own first and then the chain over the rest; `gate.rs#pairing` wants each `call_indirect`'s table to be the class
  less its owner. Nothing in `machine/source.rs` changes: no field on `Src::Apply`, no walk for tail position. The claim
  stated by hand is that the chain's order is free, since the members are distinct (they come from a sorted set and each
  step tests the index against a literal); like the guarded loop's it is a reading, not a conversion, and it does not
  name a position. The lowering is 39 lines added and 3 removed in `jit/lower_wat.rs`: a site whose class holds the owner
  tests the index against own, calls own directly in the then-arm (which the loop form turns into sets and a branch when
  it is a tail) and calls through the smaller table in the else-arm; a class of own alone gets an empty table. Of 26 terms
  (`e2_terms_all.tsv`: a2's twenty and six with sites that are not tails, `e2_terms_nontail.tsv`) 24 compile, and all 24
  are `Accepted` on the unchanged tree, the guarded loop and this, and agree with `eval` at nine depths to 1000
  (`e2_gate_table.txt`). Through `JitEngine::apply` the continuation-passing term answers its closed form to 10^8
  (`e2_apply_d2_t2.txt`). Gate work against the guarded loop: 2.8 to 5.0% more on eight tail terms and 1.3 to 1.4% less on
  two; on the continuation-passing term 27.9% over the unchanged tree against the loop's 22.7%. The five terms whose only
  such sites are not tails, which the guarded loop leaves as they are, cost 25 to 36% more gate work, and the term with
  both kinds 19.1% against 6.1%. The continuation does not double: one guard adds 14 to 21 thousand work and 21 to 26 lines
  of WAT, nine guards 53 thousand and 169 lines (`e2_guards_out.txt`). Each guarded owner adds a table, on 16 of the 24 terms and at most 7
  in a module; `MAX_TABLES` (100) counts a module's tables, so a module near it can pass it by this (no such module was built in this spike). The 86
  recorded templates change in nothing, WAT, verdict, tables or work: none has the owner in a class it calls
  (`e2_b2cmp_out.txt`). The suite is 533 passed and 1 failed, `a_pointer_record_calling_its_own_class_pairs`, whose
  precondition (a table that holds the owner) no longer exists, so its verdict assertion never ran
  (`e2_suite_d2_failure.txt`); the typed family passes and no golden moves. Fourteen mutants over the 26 terms
  (`e2_mutsum_out.txt`): a guard against own plus one, swapped arms, a then-arm that calls another member, an else table
  that keeps own or drops another member, a wrong environment or argument word, an unguarded lowering, a reading without
  own first; each is rejected by the pairing, the walk or the shape check, or `NotCovered` for a cycle, on every term
  whose class holds its owner, and no accepted wrong value was built. The one exception is the mutant that marks a class
  without own, in the reading and the lowering alike: 8 terms `Accepted` whose modules wasmtime refuses
  (`e2_mut_anyclass.txt`; the next bullet). With the pairing loosened to take the full table as well, the full table is
  rejected by the walk on all 16 (`e2_mut2_elsefull.txt`), and the unguarded lowering is `Accepted` on the 9 terms whose
  class is own alone, where there is no chain to reorder, and rejected on the other 7, whose class has another member
  (`e2_mut2_noguard.txt`).
  Retired instructions a level through `apply` (`e2_ic_slopes.txt`, 6 runs a cell on CPU 4, two batches): 62.8 on the
  continuation-passing term against the guarded loop's 61.7 and the unchanged tree's 213.6; the gap of about 1.1 is not
  explained, the two WATs differing by one table and its name. On the one term measured with a guarded site that is not a
  tail: 196.4 a level against 214.0 unchanged, with about 21.5 million more at start-up, so it is cheaper past about 1.2 million
  levels (cause inferred: a direct call in place of the table call). Not done: a clean build of the guarded loop; the doc
  comments and the tour; a variant that guards tail sites alone, which needs the position walk back in the trusted part and
  so is the guarded loop; a variant where the lowering's table picks the reading site by site.
- **The gate accepts modules wasmtime refuses, and the engine never asks it about one** (e3, 2026-12-23, on d7b07d0f,
  nothing kept; probe `docs/runs/2026-12-23/e3_probe.rs.txt`; runs `2026-12-23-e3-repro-anyclass2`, `2026-12-23-e3-files`,
  `2026-12-23-e3-files2`, `2026-12-23-e3-matrix-t2`, `2026-12-23-e3-matrix-x4` and `2026-12-23-e3-matrix-extra`;
  `PARKED.md`, "A module that is not valid wasm can be `Accepted`", holds the item). The machine's stack kinds are a word
  and a compare bit (`K` in tatic-wasm's `machine.rs`): it has no `i32` apart from `i64`. `wrap` and `extend` are unary word rows
  and `extend` is the identity, so the shape check counts words, and which words are `i32` is left to the printed header
  and to wasm validation. No doc claims otherwise: `docs/proven.md` names the order as a precondition ("the gate still
  runs after wasmtime has validated the module"). `jit.rs#try_install` instantiates before it calls the gate, and a
  refusal there was, at 9aae47cc, `CacheEntry::NotCompilable`, the entry of a term outside the fragment, which no counter records: for
  a2's mutant the engine answered through the interpreter with every counter but `interpreted` at 0
  (`a2_r_anyclass_apply.txt`), and the `Accepted` came from calling the gate directly. The refusal is "type mismatch:
  expected i64, found i32" at offset 214: an `i32.wrap_i64` whose result `local.set 0` stores into the `i64` first
  parameter of a `Direct` record (`e3_repro_anyclass_out.txt`, `e3_files2_out.txt`, `e3_t2_anyclass.wat.txt`); with the
  wrap deleted, or an extend added after it, the module validates and answers 10 at 10 (`e3_files_out.txt`). On the
  unchanged tree, mutating one instruction site at a time from a fixed operator list over 13 compiled terms gives 5020 mutants
  (`e3_cats_all.txt`; raw `e3_matrix_t2_out.txt` and `e3_matrix_x4_out.txt` for 6 of the terms, the other 4457 lines in the
  folder of run `2026-12-23-e3-matrix-extra` alone): 1609
  `Accepted` and refused by wasmtime, 377 `Accepted` and valid, 3034 rejected. The accepted and refused are the edits that
  leave the word at their site unchanged and change a wasm type: an `extend`, or a `wrap` on a word already below 2^32,
  dropped, inserted or swapped, a `const` turned into an `i32.const` or back. A slot retargeted or any other instruction dropped is never among them. The 377
  valid ones answer as `eval` at eight depths, which is weak evidence: 352 are insertions the model reads as the identity, 25 are slot
  swaps that happen to agree, and a trap on both sides counts as agreeing. Not tried: the record's environment flag, its width, the tables, a call's target, a
  `call_indirect` whose callee has another signature, traps. That a valid module cannot differ is argued, not proved:
  every producer of an `i32` has a zero-extended word in the model, so the identity agrees with `i64.extend_i32_u`.
  Options, the first built later (the bullet "The guard by class in the tree"), the others not: count the refusal (a failed `instantiate` as `FailedVerification`, one line; what else relies on
  `NotCompilable` there was not checked); an `i32` kind in `machine.rs`'s shape check, so that `Accepted` implies a body
  that validates (60 to 80 lines by estimate); a wasmtime validation inside the gate, which puts wasmtime in the trusted
  layer.
- **The guard by class in the tree** (decisions f1 and g1, 2026-12-23; commits 36c63ab6 and 5be622a9, and the one after
  them for the fix below; six reviews and probes on 5be622a9 against 9aae47cc, each then fact-checked, the corrected
  summaries kept as `docs/runs/2026-12-23/f1_rt_check.txt`, `docs/runs/2026-12-23/f1_rl_check.txt`,
  `docs/runs/2026-12-23/f1_ms_check.txt`, `docs/runs/2026-12-23/h2_check.txt`, `docs/runs/2026-12-23/h3_check.txt` and
  `docs/runs/2026-12-23/g1_check.txt`; their runs are the rows `2026-12-23-g-rt-1` to `-16`, `-g-rl-1` to `-10`, the six
  `-g-ms-` rows, `-g-h2-1` to `-9`, the 23 `-g-h3-` rows and `-g-g1-1` to `-9`; a loaded machine throughout, so no time below is one
  side of a comparison). A closure call whose class holds its own function tests the head's index against that function ahead of the
  `call_indirect` and calls it directly, and `loop_form` turns the tail case into the loop's jump. The trusted half is
  `Dispatch::without`, a source reading that tries the owner first and then the class less it (`SEnv::call_dyn`), and a
  pairing that wants each call's table to be its class less its owner (`gate.rs#pairing`). A module the engine refuses
  after lowering is now `CacheEntry::FailedVerification`, which `stats.verification_failures` counts. The suite is 536
  passed, 0 failed (run `2026-12-23-f1-suite-2`).
  On the final code (`f1_ms_compare.tsv`): of the 26 probe terms 24 compile on both trees, all 24 are `Accepted` and
  agree with `eval` at nine depths to 1000. Gate work is unchanged on the 8 terms with no guarded site, 8.3 to 20.5% more
  on the 10 whose guarded sites are tails and 16.6 to 28.7% more on the 6 with a guarded site that is not a tail, each of
  the 16 with one more table (at most 7); that is 2.1 to 5.8% under the spike's figures for the same 16 (cause not
  isolated). The 86 recorded templates are unchanged in WAT, verdict and work (`f1_ms_b2_compare.txt`). Through
  `JitEngine::apply` the continuation-passing term answers at 10^6, 10^7 and 10^8, and the unchanged tree traps at
  3 million (`f1_ms_apply_head.txt`, `f1_ms_apply_base.txt`).
  The trusted half, attacked (`f1_rt_mutsum.txt`, `f1_rt_mutsum_src.txt`, patch `patches/f1_rt_mutants.patch`; the
  per-term rows in the folder of run `2026-12-23-g-rt-16`, `mutant_out`): 17
  mutants of the lowering over 35 terms (43 for three of them), each under the pairing as built and under one loosened
  to take the whole class too, and 3 of the source reading. No `Accepted` module differs from `eval` at nine depths; the 25 terms with a guarded
  site are rejected, by the walk, the pairing or the shape check according to the mutant, and one mutant (the argument
  loads swapped) changes no WAT. The lowering of 9aae47cc under the loosened pairing has 14 of the 25 `Accepted`, agreeing
  with `eval`, and 11 rejected by the walk. Only with the source reading also changed to drop the owner, and the lowering
  left unguarded, are 33 `Accepted` of which 25 trap where `eval` answers (`f1_rt_mut_Snoown_noguard.txt`): in these runs it is the
  reading's owner-first rule and the pairing that hold, and under the loosened pairing the walk alone lets 14 through. A source reading with the owner last, or the whole class, rejects 11 terms the built one
  accepts. In the suite (`f1_rt_suite_failed.txt`) the ten lowering mutants that finished fail the same three tests, as does the
  reading without the owner; the other two readings fail one, the double mutant two, and two lowering mutants did not finish. Not covered there: a
  guarded site with several arguments (the flat self-application terms tried are `NotCovered` for a call cycle; such
  sites are taken up in the next bullet), a class with a member listed twice, depths past 600000 for the two compiled terms with a guarded site that is not a
  tail (`f1_rt_depth2.txt`; the other three ran interpreted through `apply`).
  The lowering, reviewed (58 probe terms on both trees by its count; the `f1_rl_out5_` and `f1_rl_outb_` files): no wrong value, no
  module wasmtime refuses, no verification failure. It found the lowering counting an argument's closure calls by
  walking the argument again at every call, quadratic in the depth of a nest of calls in argument position: compiling
  an 8000-deep nest took 6.6 s and 8.4 s on two shapes against 0.20 s and 0.14 s on the unchanged tree
  (`f1_rl_cost_5_compile_deep.txt`, `f1_rl_cost_b_compile_deep.txt`). Fixed: one walk a function records each node's
  count (`lower_wat.rs#closure_calls`), and the same two compile in 91 ms and 82 ms (`f1_i1_lower_cost.txt`, run
  `2026-12-23-i1-lower-cost-2`; another session of the same machine, so the two sets of times are not an A/B). A test
  now pins a guarded call under an operator against the interpreter
  (`stack_tests.rs#a_guarded_closure_call_under_an_operator_answers_as_the_interpreter`).
  The table cap (h3; `h3_b_small_base.txt` to `h3_front_new.txt`, `f1_rl_out5_typedm.txt`, `f1_rl_out5_members.txt`):
  tables are one for each class less its owner, so a class called by a member and by another function takes two. One
  class with 100 guarded members, or 51 continuation-passing loops in one module, is declined for `TableCap` where the
  unchanged tree has 1 and 51 tables (`f1_rl_outb_typedm.txt`, `h3_work_base.txt`). In the four families tried and the
  fuzz, no term was found that the unchanged tree installs and the cap now declines: the
  100-member terms are ill-typed or `NotCovered` there, and the 51 loops are `NotCovered` over the work budget on both
  (5.35 million against 2^21, measured with the budget lifted, `h3_work_base.txt`). The guard's work did move two terms: on the family of m
  loops it adds 20% at m = 1 falling to 9.5% at m = 26, so 27 and 28 loops are installed on the unchanged tree and
  `NotCovered` over the budget here. `compile_fuzz` prints the same counts on both trees (0 of 300 over the cap; `f1_ms_fuzz_head.txt`, `f1_ms_fuzz_base.txt`) and no
  generator of it puts an owner in a class it calls (inferred from equal table histograms). Not tried: a class called
  at several widths, a well-typed class with two member callers.
  The variant that guards tail sites alone (h2, spiked, `patches/h2_variant.patch`, not built; `h2_work_table.txt`,
  `h2_mut_summary.txt`, `h2_counts.txt`): the gate takes each site's reading from the table the lowering names (the
  class less the owner reads owner first, the whole class reads as before) and the pairing takes either. The 10 tail
  terms cost what the built guard costs, the 5 terms whose guarded sites are not tails cost what the unchanged tree
  does, with no added table, and the term with both costs 10.6% over the unchanged tree against 16.6%; the suite is 535
  passed, 0 failed. Its trusted part is 20 code lines added and 3 removed over 9aae47cc against the built one's 10 and
  4, and the gate no longer forces the guard: of 15 mutants 11 are rejected on 2 to 16 terms, and four are `Accepted`
  on all 24, three of them with the answers of `eval` (two lose the loop on every tail term) and one with 11 modules
  wasmtime refuses (a dropped `wrap`). No mutant was run without the gate, so none is known to give a wrong value.
  The counted refusal (g1 survey; `g1_store_run2.txt`, `g1_drv4_out.txt`, `g1_cps_run8.txt`, probe `g1_probe.rs.txt`):
  an `instantiate` can fail with no fault in the compiler. `JitEngine` keeps one wasmtime `Store` and each cache
  entry that reaches `instantiate` leaves an instance in it; wasmtime 42.0.1 allows a store 10000 instances, 10000
  tables and 10000 memories. One engine's first refusal came at entry 10000 for terms with no table, 5000 with two
  tables and the allocator's memory, and 1428 with seven tables, and each term after it was interpreted, with the right
  answer, and counted as a verification failure (21 failures in the 21 terms from the first refused one on). In the
  families probed no limit on a module's shape was reached under the compile caps; the largest terms did not finish the
  gate inside the probe's 45 s. Before 5be622a9 the same engine would stop compiling at the same entry with
  no counter moving (read in the code, not run). The limit went with a store for each entry (next bullet); the
  guard's costs are parked as `PARKED.md`, "The guard by class costs a table for each guarded owner and 8 to 29% of the gate's work".
  Not done: any timing or retired-instruction count of the final code; the allocator's timing on an idle machine (the
  timing cores read 18% and 34% and the machine 39% in one 5 s sample taken by hand, over the timed wrapper's limits; no
  timed run was launched).
- **After the guard: a store for each entry, and guarded sites with several arguments** (decisions i1 and j1, item k2,
  2026-12-23; commits bd65592b and 71f60be9; evidence in `docs/runs/2026-12-23/`).
  A store for each entry (i1): an installed entry owns its wasmtime `Store` (`jit.rs#Installed`) and the engine keeps
  none, so a candidate refused after `instantiate` drops its instance with its store (read in the code; an installed
  entry is dropped only with the engine), and the entries of an engine are not counted against one store's 10000
  instances, tables and memories. 10001 distinct terms
  install in one engine with no verification failure
  (`jit/tests.rs#an_engine_installs_more_entries_than_one_store_holds_instances`, ignored, about a minute; on the tree
  before, the same loop ended at 10000 compiled and 1 verification failure, run by hand and not recorded), and
  `jit/tests.rs#each_installed_entry_has_a_store_of_its_own` reads the ownership in the default suite. The peak commit of that
  test's process tree was 491 MB with 10001 entries and a store each against 505 MB with 10000 entries in one store
  (runs `2026-12-23-i1-store-mem` and `2026-12-23-i1-store-mem-base-2`: debug build, cargo included, one run each at 89%
  and 97% machine load; a first base run, `2026-12-23-i1-store-mem-base`, rebuilt the crate and read 1425 MB), so
  a store's cost did not show at that resolution, which is coarse. Not measured: the time of an install or of a call. The suite of tatic and tatic-wasm is 539
  passed, 0 failed (run `2026-12-23-i1-suite`, on the work tree that became the two commits, the ignored test counted).
  The guard's shape (j1): the built guard stays, over the variant that guards tail sites alone.
  Guarded sites with several arguments (k2): they are accepted. Continuation-passing loops whose continuation takes two
  or three arguments, passed on in another order, are `Accepted` and installed, the tail site as the loop's jump and a
  site under an `add` as a call (read in the WAT by hand; the test asserts the answers and the install), and agree with `eval` at six depths to 1000
  (`stack_tests.rs#a_guarded_closure_call_with_several_arguments_answers_as_the_interpreter`); the review's "none was
  `Accepted`" held for the flat self-application terms it tried. The 17 lowering mutants of
  `patches/f1_rt_mutants.patch` and two more that swap the argument loads in one arm of the guard alone, over six such
  terms, the gate called alone (`k2_multiarg_mutants.txt`, `patches/k2_multiarg_mutants.patch`; run `2026-12-23-k2-multiarg-mutants` holds 18 of
  the mutants, and the one with the arms swapped printed nothing there inside 300 s and was read in a second call that did not run the module, not recorded as a run): all
  114 are `Rejected`, and the unmutated lowering is `Accepted` on the six. The mutant that swaps the loads in both arms
  now changes the WAT; under it and the two one-arm swaps five of the six modules answer differently from `eval` (the sixth continuation is commutative). Each differs at a depth among the
  engine's verification samples, so in the engine the samples would refuse them too: the run shows the gate refusing them alone, not that only the gate does. Not tried on these terms: the mutants of the source reading, and the loosened pairing (both tried in the next bullet).
  Not done: the allocator's timing (one 5 s sample by hand, not recorded, read 77% for the machine and 72% on each timing core; no
  timed run was launched; a request made later was refused, next bullet).
- **A short thread is interpreted; a grown stack worked in four spiked cases at about a millisecond a call; the trusted reading and the pairing hold on sites with several arguments** (decision l1, items m2 to m4,
  2026-12-23; commit 9b59ca33; evidence in `docs/runs/2026-12-23/`).
  A short thread (l1): `JitEngine::apply` from a thread with less room than the engine's Wasm stack limit is served by
  `eval`, whatever the cache holds, counted as interpreted, and nothing is compiled or cached there
  (`jit.rs#apply`; `stack_tests.rs#a_first_call_from_a_small_thread_is_interpreted_and_caches_nothing` and
  `#an_installed_entry_is_not_entered_from_a_small_thread`, which failed with `Err(Trap)` against `Ok(10)` on the tree
  before, run `2026-12-23-l1-red`, and pass after, run `2026-12-23-l1-green`, 177 passed). Its cost: `eval` recurses on the native stack with no depth test, so from
  such a thread a deep recursion that is not a tail call ends the process where the trap was an answer. One probe
  (cargo's test profile, which is opt-level 1 here, a 1 MiB thread, an engine built on a `CHECK_STACK` thread, the self-call that adds 1 a level; by hand, not
  recorded) answered at depth 1000 and overflowed at 3000 (`PARKED.md`, "The interpreter overflows the native stack at depth"; the last bullet of this section replaces l1, and both tests named here were rewritten with it).
  A grown stack (m2, spike, nothing kept; `patches/m2_grown_stack_spike.patch`, `m2_grown_stack.txt`; runs
  `2026-12-23-m2-grown-stack` and `2026-12-23-m2-grown-stack-cost`): the short-room call run inside `stacker::grow` at
  the limit plus the margin and 64 KiB. From a 1 MiB thread with an engine whose limit is 128 MiB, the first call compiles,
  passes the gate and installs on the segment (compiled 1, interpreted 0); the self-call answers at 200,000 and 3
  million levels; the diverging term answers `Err(Trap)` after about 3 s and the engine answers the next call; the
  continuation-passing loop answers at 10 million. So wasmtime enters, traps and returns on a stacker segment on
  Windows, in these four cases. The cost: 2000 calls at depths under 50 took 1.8 to 2.0 s in all on a grown segment (2.7 s in the first run) against 0.6
  to 1.0 ms in all on a thread with room, 0.3 to 0.5 microseconds a call (three rounds, the test profile at opt-level 1, machine under load, wall time of one process each, no
  lease): 0.90 to 0.99 ms a call. The cause is not isolated; a new segment of the engine's 128 MiB limit for each call is the inference, and the grown arm's loop also holds the first call's compile and gate (about 40 ms for three calls in the first case). Not tried: one segment kept
  for the thread, a smaller limit, a release build, or the interpreter's time for the same calls (the kept segment and the interpreter's time are in the next bullet).
  The allocator's timing (m3): not done. One quiet-machine request was refused at 41% for the machine and 29% and 31%
  on the timing cores (run `2026-12-23-m3-alloc-timed-1`); the two exes of `docs/runs/2026-12-23/scripts/e4_timed.sh` are no longer in the
  session's scratch folder and were not rebuilt for a run that could not start.
  The source reading and the pairing on sites with several arguments (m4; `m4_multiarg_src_mutants.txt`,
  `docs/runs/2026-12-23/scripts/m4_matrix.sh`; run `2026-12-23-m4-multiarg-src-mutants`, the gate called alone on the six terms of k2, 38
  configurations, 228 rows): each of the three source-reading mutants of `patches/f1_rt_mutants.patch` (the owner dropped, the owner last, the
  whole class) against the built lowering is `Rejected` on all six, under the pairing as built and loosened. Under the
  loosened pairing the built lowering stays `Accepted` on the six and the 19 lowering mutants stay `Rejected` on all
  six (the one with the arms swapped did not return inside 120 s again and its verdict was read without running the
  module). 24 rows are `Accepted`: the 6 of the built lowering under the loosened pairing, agreeing with `eval`; 6 of
  the whole-class reading with the unguarded lowering over the whole table under the loosened pairing, which agree with
  `eval` at the six depths (the coherent unguarded design, which takes a frame a call); and 12 of the reading without
  the owner with the unguarded lowering over the table less the owner, under either pairing, which answer `Err(Trap)`
  at depths 2, 3, 7 and 1000 where `eval` answers, and no other value at the six depths. As on the one-argument terms, a wrong module is accepted
  only with the trusted reading itself changed to match it. Not recorded: which check refuses each rejected row (recorded in the next bullet).
  The suite of tatic and tatic-wasm at 9b59ca33: 538 passed, 0 failed (run `2026-12-23-l1-suite`, ignored tests not run; two comment lines of `jit.rs` changed after it).
- **One kept segment runs a short thread's calls at the speed of a thread with room; the walk refuses most of the mutants** (items o2 to o4,
  2026-12-24, spikes on 737abeed, nothing kept; evidence in `docs/runs/2026-12-24/`).
  A kept segment (o3; `o3_kept_segment.txt`, `patches/o_probe.patch`, `docs/runs/2026-12-24/scripts/o3_run.sh`; run
  `2026-12-24-o3-kept-segment-2`, after a first run that found no exe, the spike's code not compiling, as a build by hand showed, not recorded): one Windows fiber of the engine's limit plus
  the margin and 64 KiB, made once on a 1 MiB thread by test code, each call switched to it. The four cases of the
  grown-stack spike answer the same: the first call compiles, passes the gate and installs on the fiber (compiled 1,
  interpreted 0), the self-call answers at 200,000 and 3 million levels, the diverging term answers `Err(Trap)` (1.3 s for its three calls) and
  the next call answers, and the continuation-passing loop answers at 10 million. 2000 calls at depths under 50 took
  0.66 to 0.67 ms in all on the kept segment, 0.67 to 0.71 ms on a thread with room and 20.6 to 28.8 ms through l1's
  interpreter path on the 1 MiB thread (three rounds in one process each, cargo's test profile at opt-level 1, machine
  under load, wall time, no lease): about a third of a microsecond a call kept or with room, and 10 to 14 microseconds
  interpreted, 31 to 43 times the kept segment. 2000 empty `stacker::grow` calls took 16 to 24 ms at 1 MiB, 159 to 197 ms
  at 16 MiB and 1.19 to 1.23 s at 128 MiB, so a new segment costs about 4.6 microseconds a MiB from 16 MiB up (about 10 microseconds at 1 MiB), some 0.6 ms at the
  128 MiB of the grown-stack spike: about two thirds of that spike's 0.9 to 1.0 ms a call, measured in another run, the rest unexplained. Not tried: a
  panic or the gate's unwind at its work cap crossing the fiber, a term whose compile or gate recurses deeply on the fiber (the terms are small, and deep checks run on `CHECK_STACK`), the thread's exit with the fiber alive, a thread that is
  already a fiber or calls again from inside the segment, more than one thread, two engines of
  different limits on one thread, a smaller limit, the memory a kept 128 MiB reservation commits, any platform but Windows, a release build (the panic, the work cap, the thread's exit, a thread that is a fiber and the commit are tried in the next bullet). The spike enters past the room check by a
  door added for it (`call_with_room_for_spike` in the patch), since `stacker::remaining_stack` reads a limit that only `stacker::grow` sets (read in stacker's source, not run): a built version needs the
  room check to know the segment.
  The refusing check (o4; `o4_refusing_check.txt`, `docs/runs/2026-12-24/scripts/o4_matrix.sh`; run `2026-12-24-o4-refusing-check`): the
  matrix of the bullet before, the probe printing the gate's layer and reason. All 228 verdicts are the same as there.
  Of the 204 `Rejected` rows the walk refuses 156, the pairing 30 and the shape check 18; none reaches the kernel. The
  three source-reading mutants against the built lowering are all refused by the walk (36 rows). Of the 19 lowering
  mutants under the loosened pairing, the walk refuses 15, the shape check 3 (`guardall`, `skipenv`, `skipset`) and the
  pairing 1 (`then_other`, a callee the source does not call). The pairing as built refuses the whole-table lowerings
  (`fulltable`, `noguard_full`) under the two changed readings tried with them (24 rows); loosened, it leaves them to the walk, which refuses all but the
  whole-class reading with the unguarded whole-table lowering. The commonest reason, 96 rows, is that the branch
  conditions differ: the machine and the reading both branch at that point, on conditions that are not equal (read in `sim.rs`, where the walk raises it; the rows do not say which test is the odd one).
  The allocator's timing (o2): still not done. The two exes were rebuilt (run `2026-12-24-o2-build`, scripts `docs/runs/2026-12-24/scripts/o2_build_both.sh` and `o2_build.sh`, which name the session's scratch paths; kept with
  their source in that run's folder, while `docs/runs/2026-12-23/scripts/e4_timed.sh` reads them from the session's
  scratch folder), and three quiet-machine requests were refused at 34%, 47% and 49% for the machine with the timing
  cores at 14 to 38% (runs `2026-12-24-o2-alloc-timed-1` to `-3`; a later request was admitted, next bullet).
- **The kept segment passes seven more cases and needs four things on Windows; two thread designs rival it; the allocator's change does not show in medians on a quiet machine** (decision n2, items p2 and p3,
  2026-12-24, spikes on deb468f6, nothing kept; evidence in `docs/runs/2026-12-24/`). The user chose the kept segment
  (n2, in the session; recorded here and in `PARKED.md`) over a depth test in `eval`; it is not built, its home and shape being open (below).
  Seven cases (p2; `p2_kept_cases.txt`, `patches/p2_probe.patch`, which also carries the mutant switches of the bullet before, inert here, `docs/runs/2026-12-24/scripts/p2_run.sh`; run
  `2026-12-24-p2-kept-cases-2`, and `2026-12-24-p2-kept-cases` for the first seven, with the same answers), each from a 1 MiB thread on the
  fiber of the bullet before. The gate's stop at its work cap: `doubling(13)`, which a test pins over the budget, first called on the segment is declined
  once for no proof, answers as `eval` both times and is interpreted on the second call from the cached decline (the reason string was not printed; that the kernel's unwind is caught where it is
  raised, on the segment, is `within_work`'s code, not something the probe saw). A panic caught on the segment leaves it usable; one caught there and raised again on the
  caller's stack arrives with its payload, and the segment answers after. A thread that ends with the fiber alive:
  the page probed stays committed, and is free when the fiber was deleted first; 200 such threads added 4.4 MiB of
  commit against none for 200 that delete it (the reservation was not measured; presumably 128.5 MiB each stays). On a thread that is already a fiber (inside `stacker::grow`)
  `ConvertThreadToFiber` answers null, a segment made from the current fiber answers, and `stacker::grow` runs inside
  a segment and after it. Commit: making the segment adds 0.1 MiB, a call of 3 million levels leaves 46 MiB committed over the closed baseline
  until the fiber is deleted, and one `stacker::grow` of that size commits about 128 MiB. What reads the room: on the
  segment `stacker::remaining_stack` answered 129.5 MiB against a segment of 128.5, and the kernel's
  `has_check_room` answered true: both measure against the thread's own limit, learned before the segment, and the segment happened to lie above
  the thread's stack; below it both would read no room, and above it a recursion can run off the segment's end unwarned. So a built segment on Windows needs four things the spike does not have: the fiber deleted when the thread
  ends (and a choice about converting the thread back); the current fiber taken where the thread already is one; a panic caught on the segment and raised again off
  it, which is a `catch_unwind` outside test code (`scripts/check/catch_unwind_check.sh`: a catch that re-raises is what its list admits, and the list only shrinks, so an exception to that rule), or
  a guard at the fiber's entry that aborts; and the kernel's floor (`crates/tatic-kernel/src/stack.rs`) and the engine's room check told of the
  segment, with the thread's own limit learned first (`stack.rs#learn_floor`), stacker having no way to be told. Elsewhere than Windows nothing was tried. Still untried from the bullet before: a deep compile or gate on the
  segment, more than one thread, two engines of different limits, a smaller limit, a release build.
  Two rivals (three rounds each, cargo's test profile at opt-level 1,
  under load, no lease). A scoped thread of the segment's size for each call, timed as the kept segment was (2000 calls at depths under 50): 197 to 203 ms, about 100
  microseconds a call; the call compiles and runs on the thread, answers at 3 million levels, and a panic comes back through `join`, which built code would raise again with no
  `catch_unwind`, in safe code. A kept worker thread: 2000 empty round trips over two channels take 2.5 to 3.1 ms,
  1.3 to 1.6 microseconds a trip; that is the trip alone, with no engine call, no depth, no panic and no engine or store lent across it, all untried. On a thread of its own the
  limits stacker and the kernel read are the thread's, and its stack goes when it ends. Against these: a third of a
  microsecond on the kept fiber or a thread with room, and 10 to 14 interpreted.
  The allocator's timing (p3; `p3_analysis_run6.txt`, raw `p3_times_run6.txt`; run `2026-12-24-p3-alloc-timed-6`,
  admitted at 20.6% for the machine and 2.4% and 2.7% on the timing cores, after five requests refused at 17 to 41%,
  two of them, at 17% and 25.5%, for the first timing core alone at 5.3% and 6.0%; runs `2026-12-24-p3-alloc-timed-1` to `-5`): the alternation of e4, 12 repetitions of 5 applies an arm at 20 million
  iterations. The rebuilt exes are named the other way round from their trees' order (the one named old is 254d0428, with the
  allocator's change; the one named new is 4fade830, before it; checked by the allocator's text in each exe), so the file's signs are reversed; read the right way,
  the tree with the change against the tree before it differs by -0.2% on medians (+0.6% without each process's first
  apply), +1.5% on bests and +0.2% on paired medians, with single pairs from -2.7 to +6.2%, and the two halves of one
  arm differ by 3.2 and 3.5% on medians and 0.3 and 2.1% on bests, at medians of 5.8 to 5.9 ns an iteration (5.3 to 8.1 over all applies). On medians no difference is detectable: the 1.7% the count gives is under the spread between halves. The bests differ by about what the count gives, with one arm's halves 0.3% apart and the other's 2.1%, so they do not settle it either way. The
  two exes differ by all of b9a94796's allocator (the declared maximum, the space-left test, the trap on a refused grow) and by nothing else in a release build.
- **A kept worker thread carries real calls at about five times a direct call; wasmtime's own fiber at the engine's limit is slower than interpreting; the allocator's change is 1.76% by count at the timed size** (items r2 and r3 and a survey, in the session,
  2026-12-24, spike on f216a6a6, nothing kept; evidence in `docs/runs/2026-12-24/`). How a short thread gets its stack is open again: the kept segment was chosen (n2) before these rivals were measured, and this is what the choice now rests on.
  The spike (`r2_worker_async.txt`, `patches/r2_probe.patch`, `docs/runs/2026-12-24/scripts/r2_run.sh`; run `2026-12-24-r2-worker-async`; cargo's test profile at opt-level 1, under load, no lease) runs the cases of the kept fiber, from a 1 MiB thread on an engine built with room, two ways.
  A kept worker thread of the limit's size plus the margin and 64 KiB, to which the caller lends the engine, the term store and a closure over a channel and waits (one lifetime-erasing `transmute` of the boxed job, sound because the caller waits for the job before it returns; the compiler checks `Send`; the rest is std): shallow calls, 3 million levels, a trap with the calls after it, and 10 million levels of continuations all answer, compiled on the worker. 2000 calls at depths under 50 take 3.7 to 5.1 ms, 1.8 to 2.5 microseconds a call, against 0.72 to 0.89 ms on a thread with room in the same run record (a process a case): four to seven times. On the worker `stacker::remaining_stack` reads 128.3 MiB and the kernel's `has_check_room` is true, both rightly. Starting it and making the first call adds 1.7 MiB of commit, the deep call leaves 46 MiB over that committed until the thread is joined, and after the join commit is at that level again. A panic in a job ends the worker; the caller takes the payload from `join` and raises it with `resume_unwind`, no `catch_unwind` (the test catches it only to read it), and the next call starts a new worker and answers. Untried: a panic from inside `apply`, more than one calling thread, a deep compile or gate on the worker, a call from the worker back through it, a release build (where a direct call gets cheaper and the trip does not), any platform but Windows.
  wasmtime's `Func::call_async`, polled once with a no-op waker, which runs the call on a fiber wasmtime makes (a switch of eight lines in `Installed::invoke`, with the room check skipped, which a built one would redefine for this path; the engine already sets `async_stack_size` to the limit plus 2 MiB, and wasmtime 42 asks no async setting of the store): the same four cases answer. 2000 shallow calls take 59 to 65 ms, about 30 microseconds a call, two to three times the 10 to 14 interpreted of the bullets before (another run); on an engine with the 512 KiB limit 27 to 32 ms, 13 to 16 a call, about the interpreter's. Read in wasmtime-internal-fiber 42.0.1's `windows.rs`: a `FiberStack` on Windows is only a size, each call makes its fiber with `CreateFiberEx`, and a custom stack is refused, so the stack the store keeps between calls saves nothing there. The deep call leaves commit unchanged. Elsewhere than Windows nothing was tried here; there wasmtime keeps a mapped stack per store, and the next bullet finds the order of the two reversed.
  Prior art (a Sonnet web survey, its cites not rechecked here): rustc runs the compiler on a thread made with a large stack and grows by stacker's segments within it, the two mechanisms weighed here used together; stacker and wasmtime's fiber both catch a panic on the switched stack and raise it again on the caller's, as the kept segment would have to; V8 and SpiderMonkey take a stack limit from the embedder for each thread, which wasmtime's limit, fixed in the engine's config, does not allow. No embedder was found that uses `call_async` only for stack room.
  The count (r3; `r3_alloc_count.txt`, `docs/runs/2026-12-24/scripts/r3_count.sh`; run `2026-12-24-r3-alloc-count`): the two timing exes of p3 at 5 applies a process, 10 and 20 million iterations, two batches of 3 runs an arm, bests within 0.5% between batches of an arm at 10 million (one batch read high; the lower best of each arm is used) and 0.02% at 20. The tree with the allocator's change retires 113.92 instructions an iteration and the tree before 111.95, a difference of 1.97, 1.76%, and the whole process at 20 million differs by the same 1.76%. So the +1.5% the bests of the timed run showed is about the size the count gives (the 1.7% of the bullets before is b4's 1.98 on another loop); the medians could not see it.
- **Under WSL2 the order reverses: wasmtime's fiber costs 1.5 to 1.8 times a direct call and the worker thread over a hundred microseconds; in a release build on Windows the worker is eight times a direct call** (items t2 and t3, in the session,
  2026-12-24, spike on 6e28697f, nothing kept; `docs/runs/2026-12-24/t_release_wsl.txt`, `patches/t_probe.patch`, `docs/runs/2026-12-24/scripts/t_run.sh`). The timing arms of the bullet before, with an interpreted arm added (the same 2000 calls from the 1 MiB thread, served by l1), three rounds each, a process a case, under load (41 to 99% when the runs began), no lease, the Windows run pinned off the timing cores and the WSL runs not pinned.
  Windows, release (t3; run `2026-12-24-t3-release-2`; `2026-12-24-t3-release` is a launch without its script): a thread with room 0.44 to 0.45 ms, 0.22 microseconds a call; the worker 3.4 to 3.5 ms, 1.7 a call, 7.6 to 7.9 times; interpreted 16.2 to 18.2 ms, 8 to 9 a call; `call_async` 46 to 60 ms at the engine's limit and 24 to 27 ms at 512 KiB. Against the bullet before (another run, another load) optimisation halves the direct call and takes the worker's 3.7 to 5.1 ms to 3.4 to 3.5: eight times a direct call, a fifth of interpreting.
  WSL2 (kernel 6.18, rustc 1.97 nightly; t2; runs `2026-12-24-t2-wsl-test` and `2026-12-24-t2-wsl-release`), where the four `call_async` cases answer, and of the worker's its timed calls, 3 million levels and the relayed panic (its other three cases were not run there). In the test profile: room 0.84 to 0.90 ms; `call_async` 1.49 to 1.52 ms at the engine's limit, 0.75 microseconds a call, 1.7 to 1.8 times; interpreted 42 to 54 ms; the worker 230 to 257 ms, 115 to 128 microseconds a call. In release: room 0.64 to 0.71 ms; `call_async` 1.04 to 1.18 ms, 1.5 to 1.8 times; interpreted 27 to 31 ms; the worker 215 to 237 ms. After the 3 million levels of `call_async` resident size stays 46 MiB up, which is inferred to be the stack the store keeps (`last_fiber_stack` in wasmtime's source; not checked by flushing it); on Windows commit does not move. The worker's cost there is the two wake-ups of a channel round trip, read from its size and not profiled; WSL2 is a virtual machine and a Linux on hardware was not tried, nor a hand-off that spins before it sleeps.
  So neither mechanism serves both: in release the worker is 1.7 microseconds on Windows and over 100 under WSL2, wasmtime's fiber 0.5 to 0.6 under WSL2 and 23 to 30 on Windows, where it makes a fiber a call and takes no kept stack (bullet before). The interpreter sits between them on each: under WSL2 the worker is slower than interpreting, as the fiber is on Windows.
- **A worker thread's wake-ups are 97% of its round trip under WSL2; spinning removes them in a burst, and with gaps between calls it was usually dearer than interpreting, under load** (items v2 and v3, in the session,
  2026-12-24, spike on bed92fe4, nothing kept; `docs/runs/2026-12-24/v_spin_split.txt`, `patches/v_probe.patch`, `docs/runs/2026-12-24/scripts/v_run.sh`; runs `2026-12-24-v-win-release`, pinned off the timing cores at BelowNormal, and `2026-12-24-v-wsl-release`, not pinned; release builds, the machine at 99% and 83% when the runs began, no lease, three rounds unless said).
  The round trip split by clocks read in the caller and in the job (v3), 2000 calls. Under WSL2 the channel worker of the bullets before spends 81 to 91 ms on the way to the worker, 5.0 to 5.7 ms in the calls and 82 to 92 ms on the way back: about 43 microseconds for each of the two wake-ups, 97% of the trip, which confirms the reading of the bullet before. On Windows the same split is 1.3 to 3.3, 0.7 to 1.5 and 1.5 to 3.3 ms (the six clock reads are about 5% of a leg there).
  A worker whose hand-off is an atomic that each side spins on a set number of times before it parks (v2; std only, the same one `transmute`; a guard dropped while the job unwinds tells the caller, which takes the payload from `join`): its cases answer on both platforms at 20000 spins (shallow, 3 million levels, a trap with the calls after it, the room readings, a relayed panic and a new worker after it). In a burst of 2000 calls, at 2000 spins or more (windows of roughly 24 microseconds to 4 ms, single readings), it takes 1.4 to 2.6 ms under WSL2, 0.7 to 1.3 microseconds a call, where the channel worker took 173 to 182 ms, `call_async` 0.84 to 1.10 and a thread with room 0.42 to 0.60: the wake-ups are gone, at about twice wasmtime's fiber. On Windows it takes 0.9 to 5.3 ms where the channel worker took 3.4 to 4.2, a thread with room 0.54 to 0.70 and interpreting 20.5 to 22.3: no clear gain, a wake-up there costing about a microsecond. With no spinning it parks on every hand-off and costs about what the channel does (140 to 151 ms under WSL2, 4.4 to 10.8 on Windows); at 200 spins, a window of 2 to 4 microseconds, it parked on 611 to 3577 of 4000 hand-offs under WSL2 (24 to 153 ms) and on 38 to 108 on Windows (1.8 to 4.6 ms). The count is of calls to `park`, which can return at once on a stale token, so it is an upper bound.
  With a gap between calls (500 calls, the caller busy for 100 microseconds or 2 ms before each, time in the calls only, two rounds, five spin counts from 0 to 200000): 4.4 to 52 ms under WSL2 and 7 to 164 ms on Windows at the 100 microsecond gap; 72 ms to 1.96 s under WSL2 and 26 to 258 ms on Windows at the 2 ms gap. That is 9 microseconds to 3.9 ms a call, mostly over the 10 to 12 of interpreting (its burst arm in the same runs; it was not timed with gaps): the cells at or under it are WSL2 at the short gap with 200000 spins and one round of two at 20000, 9 to 10 a call, and Windows never reached it (best 14). The park counts do not explain the times: at 200000 spins and the 2 ms gap 2 to 16 parks in 500 calls go with 27 to 131 ms, which a 43 microsecond wake-up cannot make, so either a wake after 2 ms idle costs far more than in a burst or the threads were descheduled by the load, and these runs cannot tell which. One setting swings two to six times between its two rounds and the order across spin counts is not stable, so no ratio is quoted; a rerun on a quiet machine would be needed for one. A worker that never parks holds a core, and its caller spins too.
  So under this load the worker served a burst and was usually dearer than the interpreter for calls with gaps, on both platforms; and the reversal of the bullet before is one of wake-up cost, not of the mechanism. wasmtime's fiber read 0.42 to 0.55 microseconds a call under WSL2 and 32 to 37 on Windows in these runs, in bursts; neither it nor the interpreter was timed with gaps, though neither has a second thread to wake.
- **A second engine at the floor limit, with a rerun on wasmtime's fiber when a call overflows, runs a short thread's shallow calls in a burst at the speed of a thread with room on Windows and 1.1 to 1.4 times it under WSL2** (option y1, spiked at the user's word, in the session,
  2026-12-24, on ae2f7a2f, nothing kept; `docs/runs/2026-12-24/y1_two_engines.txt`, `patches/y_probe.patch`, `docs/runs/2026-12-24/scripts/y_run.sh`; runs `2026-12-24-y1-win-release`, pinned off the timing cores at BelowNormal, the machine at 10% when it began, and `2026-12-24-y1-wsl-release`, not pinned, at 83%; release builds, by rustc 1.102 on Windows and 1.97 under WSL2, no lease). The design: the engine keeps a second wasmtime engine at the 512 KiB limit and each installed term a second compile and instance on it (made eagerly here, 0.5 to 0.8 ms a term on Windows and 1.3 to 4.2 under WSL2); a call from a thread without room for the large limit enters the small instance directly, and one that traps with wasmtime's `StackOverflow` is run again by `call_async` on the large engine's instance; any other trap is the answer. No thread, no fiber of ours, no unsafe code; the rerun rests on a compiled call leaving no state but `hp`, which each call resets, so an instance that trapped is used again.
  From a 1 MiB thread on an engine built with room, on both platforms: the self-call answers at 10 and 1000 with no rerun and at 200000 and 3 million with one; the diverging term answers, traps after one rerun, and answers again; 10 million levels of continuations answer with no rerun, their depth being in the heap. 2000 calls at depths under 50 take 0.39 to 0.40 ms on Windows, where a thread with room took 0.39 to 0.41, `call_async` 48 to 61 and the interpreter 17.9 to 21.7; and 0.60 to 0.65 ms under WSL2, against 0.45 to 0.58, 0.71 to 0.79 and 16.1 to 18.0. No call in them is run again.
  The rerun: the small limit answers the self-call to 32722 levels on Windows and 32736 under WSL2, in 75 and 89 microseconds (best of 20); one level more takes 3.2 and 3.6 ms, about forty times, which is not the two runs' work: wasmtime takes a backtrace at a trap by default (`wasm_backtrace` in its config), which over 32 thousand frames may be most of it, and a fiber is made (neither timed apart). At 3 million levels the rerun takes 79.5 ms on Windows where a thread with room takes 42.8, and 56.8 against 55.3 under WSL2; the Windows excess is taken to be the fresh fiber's stack, committed anew at each call, not confirmed.
  With a gap (500 calls, the caller busy before each, time in the calls, two rounds), for the arms with no second thread, which the bullet before left untimed: every arm slows with the gap, the thread with room too. On Windows a call costs 0.21 to 0.23 microseconds with room and 0.43 to 0.44 by y1 at no gap (twice y1's 0.20 in the burst of 2000, not explained; the thread with room reads the same in both), 0.8 to 0.9 and 1.2 to 1.9 at 100 microseconds, 7.2 and 21 to 44 at 2 ms; the interpreter 10 to 11, 11 to 12 and 25 to 29; `call_async` 54 to 131, 141 to 274 and 103 to 104. Under WSL2: with room 0.23 to 0.26, 1.2 to 1.9 and 14 to 17; y1 0.32 to 0.49, 1.5 to 1.8 and 15 to 26; `call_async` 0.47 to 0.50, 2.5 to 2.6 and 32 to 42; the interpreter 11 to 12, 11 to 13 and 34 to 35. Why a direct call costs thirty to a hundred times more after a 2 ms gap is not known (the caller spins on the clock through the gap; nothing was profiled; the bullet after the next infers that what the call touches has left the caches), so the gap figures of the bullet before carry this effect too. Against them, at other loads: the worker's 14 to 328 microseconds on Windows at the 100 microsecond gap stay far over y1's 1.2 to 1.9; at 2 ms its best, 53, is near y1's worst, 44. So by y1 a call with gaps costs 1.3 to 6 times a thread with room's, in two rounds.
  Not tried or not settled: the rise in memory in the diverging case (commit 67 to 1094 MiB on Windows, resident 60 to 965 under WSL2), not attributed (the backtrace of the large rerun's millions of frames is one candidate) and possibly the same without the second engine (the next bullet finds it is that backtrace, with or without the second engine); code and stores doubled for each term; a thread under about 768 KiB, where the small limit and its margin do not fit and an overflow would abort; an engine built on a short thread, whose two limits are equal and whose second engine is waste; a second instance that fails to build (the spike panics); reruns counted in the stats; the second instance built only at the first short call; `wasm_backtrace` off on the small engine (tried in the next bullet); more than one thread; a deep compile or gate on the short thread, which this design does not move (the three small terms here compiled and passed the gate on it); a machine without load.
- **Trap backtraces are most of what an overflow costs: off on the small engine, a rerun just past the small limit falls from 3 to 5 ms to 0.1 to 0.6 ms; off on both, the one diverging term measured falls from 1.2 to 1.5 s and about 0.9 GB to about a tenth of a second; a call after a gap slows as a chase through 256 pages does** (session items a2 and a3, at the user's request, 2026-12-24; spike, not kept: `docs/runs/2026-12-24/patches/z_probe.patch` on 78e338d3, the patch of the bullet above with a switch for wasmtime's `wasm_backtrace` and two tests; `docs/runs/2026-12-24/z_backtraces_gaps.txt`; runs `2026-12-24-z-win-release`, `2026-12-24-z-win-gaps`, `2026-12-24-z-wsl-release`, release builds, under 100%, 78% and 68% load; the backtrace figures are from the first and the third, the diverging and the direct calls one run each, and the two platforms differ in rustc and in pinning). The user chose the design of the bullet above (session item z1, 2026-12-24); it is built in the last bullet of this section.
  Backtraces: wasmtime captures a backtrace at a trap by default and `JitEngine` reads none (every error becomes `EvalError::Trap`; `backtrace` appears in `crates/` only as the `RUST_BACKTRACE` variable in church-bv's `driver.rs`). With it off on the small engine the call one level past the small limit, which is run again on the fiber, took 0.59 ms on Windows and 0.105 ms under WSL2 (best of 20), against 4.84 and 2.93 ms with it on and 0.10 and 0.08 ms for the deepest call the small limit answers; off on both engines read 0.69 and 0.12 ms. The diverging term from a 1 MiB thread took 1.23 s (Windows) and 1.51 s (WSL2) with backtraces on and memory rose by about 0.9 GB; off on the small engine alone changed neither (1.39 s and 0.97 s, the same rise); off on both it took 133 and 105 ms and memory rose by 1 MiB on Windows and 142 under WSL2. So the rise the bullet above left open is the large engine's backtrace, and it does not need the second engine: the same term called directly on a thread with room, as `main` runs it today, took 1.31 s and then 1.08 s on Windows with 67 to 1209 MiB committed (1.42 and 1.21 s, 53 to 943 MiB resident, under WSL2), and with backtraces off 84 and then 25 ms with 67 to 195 MiB (140 and 49 ms, 55 to 183 MiB). The 128 MiB left is about the engine's stack limit (inferred, not measured apart). Three million levels with the rerun stayed at 58 to 67 ms on Windows against 30 to 33 direct whatever the setting, so that doubling is not the backtrace (the fiber's stack is made anew for each call on Windows and kept under WSL2, where the two read 35 to 40 and 33 to 42 ms; the cause is inferred). The 0.5 to 0.6 ms a rerun just past the limit still costs on Windows over the call itself is not split.
  Gaps: on a thread with room, after a gap of each length, three things were timed twice in a row, 300 times each (medians): 512 register-only steps, a chase through 256 pages of a 1 MiB buffer that has nothing to do with wasmtime, and one compiled call. The register loop moved by about a quarter with the `pause` loop (791 to 832 ns with no gap, 932 to 992 after 5 ms, Windows; 832 to 872 and 962 to 1002, WSL2; up to a third after a sleep), so the clock's frequency can account for a small part of a forty-fold rise at most. The first call after a gap rose with the gap's length and levelled off: 0.30 to 0.33 µs with no gap, 0.8 to 0.9 after 100 µs, 4.5 to 7.5 after 1 ms, 11 to 12 after 2 ms and 13 to 13.5 after 5 ms on Windows (0.23 to 0.30, 1.3 to 3.4, 6.7 to 8.4, 11.7 to 11.8 and 15.9 to 16.5 under WSL2); the second call, straight after it, read 0.23 to 0.55 µs at every length. The chase rose in the same shape: 1.9 to 2.3 µs with no gap, 8 to 12 after 1 ms, 25 to 33 after 2 ms, 36 to 37 after 5 ms on Windows (1.3 to 1.4, 13 to 19, 30 to 32, 33 to 35 under WSL2), 130 to 146 ns a read at the end. The way of waiting mattered little at 2 ms: a loop of clock reads with `pause`, the same without it, a sleep and a loop that also walks 64 MiB gave a first call of 9.8 to 13.6 µs after 2 ms in the second Windows run and 6.4 to 11.4 in the first, the `pause` loop lowest there (a sleep was slow from the shortest asked, 3.5 to 5.8 µs after 30 µs in the second run; how long it really slept was not measured). Nor did an interruption have to be seen: after a 1 ms gap with no two clock reads over 3 µs apart the first call took 4.2 and 2.5 µs (119 and 130 gaps, the first Windows run's two rounds) against 4.6 and 3.2 after the others (in the second Windows run the gaps with a late read were 1.8 to 1.9 times slower, 3.0 against 5.7 and 4.3 against 7.9 µs: interruptions add to the cost, which remains without them). The reading, inferred and not tested: what a call touches leaves the caches or the translation buffers during the gap, as the chase's pages do, and one call brings most of it back (the chase's second pass stayed at about twice its time with no gap, 4.2 to 5.6 µs after 2 ms and over); what pushes it out (other threads on the shared last-level cache and on the core's second thread, interrupts under 3 µs) was not tested either: every run had other sessions' load, and the one request for a quiet machine was refused (`2026-12-24-z-win-gaps-timed`, total 50.4%). The gap figures of the two bullets above (the worker thread's, and the second engine's against a thread with room) carry this cost in every arm (inferred from their arm on a thread with room, which slowed too).
  Not tried: a machine without load; cache-miss counts; the sleep's real length; the cost of a rerun on Windows split into the fiber and the trap; backtraces off in a built engine (done in the last bullet); more than 300 samples a cell, or more than two rounds.
- **Built: a call from a short thread runs compiled, directly at the floor limit and again on wasmtime's fiber past it; an installed term's call no longer reaches the interpreter** (the user's decisions in the session, 2026-12-24: z1 the design, b1 the fiber for a thread too small for the floor limit, c1 the first call installs on the calling thread, d1 backtraces off). `JitEngine::room` reads the calling thread's remaining stack once a call and names one of three ways in: with room for the engine's limit and its 256 KiB margin, a direct call on the instance of the large engine, as before; with room for the 512 KiB floor limit and the margin, a direct call on a second instance of the same module on an engine at the floor limit, and, if that overflows, the same call again on the large instance through `Func::call_async`, polled once (`Stats::reruns` counts these); with less, the fiber alone. The second instance is made at the first call that wants it; a failed build is final for that entry, whose later calls of that kind run on the fiber; an engine built with little room has one limit and one engine and never takes the middle way. A term's first call still installs it on the calling thread (c1), so its compile, its type check and the samples of `verify`, the interpreter's among them, run on that thread's own stack, as they did before l1 and as they do for an engine built on a short thread: a term too deep for that stack there ended the process, until the next bullet gave the install its own room. `Stats::reruns` counts calls through `apply`, not samples. Deleted: the rule that a thread without room is interpreted and caches nothing (decision l1), `has_wasm_room`, and the case in which an engine at the floor limit counted every thread as having room, where an overflow on a thread under about 768 KiB would have ended the process. Both engines are made with `wasm_backtrace` off (the bullet above). Tests (`crates/tatic/src/jit/stack_tests.rs`): from a 1 MiB thread a shallow call takes no rerun, a call of 200000 levels takes one and answers, the diverging term takes one and traps, and the entry answers afterwards; a first call from a 1 MiB thread compiles and installs there; from a 512 KiB thread a call of 200000 levels answers and the diverging one traps, on an engine built with room, and an engine at the floor limit answers a shallow call there and traps at 200000. They pass on Windows (the crate's 458 tests, run `2026-12-24-z1-tatic-tests-2`) and, for the `jit::` filter, under WSL2 (run `2026-12-24-z1-wsl-tests-2`; the first WSL2 run failed on the test, not the code: glibc gave the thread that asked for 512 KiB the stack of a finished 1 MiB thread, so the tests now recurse down to the room they want).
  Its times as built are in the last bullet of this section (the figures of the two bullets above are the spike's, whose second instance was made with the first and whose backtraces were on unless said). Not tested: a second instance that fails to build (no test makes one fail); a compile or a gate too deep for the short thread's own stack, which this design does not move (the next bullet does); more than one thread at once on one engine (`apply` takes `&mut self`). Its costs are a `PARKED.md` entry ("A short thread's calls cost a second compile and instance").
- **Built: a term is installed with a checking thread's stack room, whatever thread makes its first call** (the user's decision e1 in the session, 2026-12-24, on the hazard the bullet above names). `compile_verify_and_apply` runs `try_install` under `gate::with_check_room`, a relay to the kernel's `with_check_room`: in place on a thread with `CHECK_SEGMENT` (64 MiB) of stack left, else on one `stacker` segment of that size, made by the kernel's `on_segment` so that its own stack floor describes the segment. The kernel's large `check_in` now takes its segment through the same function (it held the same test inline), and a call inside that segment runs in place: a segment's own room is under 64 MiB from its first frame, so the room test alone gave the gate's large check a second segment inside the install's (review finding; `stack.rs#check_room_inside_check_room_takes_one_segment`, three segments for a nest of three before, one after: runs `2026-12-24-e1-nest-red`, `2026-12-24-e1-nest-green`). So the compile, the type check, the samples of `verify` (the interpreter's and the compiled ones, which enter Wasm by the room of the stack they run on) and the gate have that room on a 1 MiB main thread and on a short thread alike; the call after the install enters Wasm by the calling thread's room, as before. Test, red first: from a thread with under 600 KiB left, the first call of a term that recurses 300 levels a unit of its argument (3600 in `eval` on the sample 12) ended the test process with a stack overflow (run `2026-12-24-e1-red`, exit 0xc00000fd; the log names no test and no frame, so that it was this test, and `eval` and not the compile or the gate, is inferred from its being the one new test of twelve) and now installs and answers (`stack_tests.rs#a_first_call_from_a_tiny_thread_installs_a_term_that_is_deep_on_a_sample`; runs `2026-12-24-e1-tests-2` on Windows, `2026-12-24-e1-wsl-tests-2` under WSL2). Under WSL2 one kernel test that this build does not touch failed in the first such run (`2026-12-24-e1-wsl-tests`) and passed in the second, `stack.rs#a_first_segment_leaves_the_thread_its_own_stack_limit` ("2091248 bytes left on a 1048576-byte stack"): it assumes a thread asked for 1 MiB has at most that, which glibc's reuse of a finished thread's stack breaks, as it did for the tests of the bullet above (cause inferred; the kernel's tests had not been run under WSL2 in this work before). Fixed after: off Windows the test bounds what is left by the segment's size, since only Windows gives a thread the size it asked for; the kernel's tests then passed 8 times of 8 under WSL2 (run `2026-12-24-g2-wsl-kernel`), which a fault seen once in two runs does not prove gone. The relay lives in `gate.rs` because the kernel may be named only there (`scripts/check/one_prover_check.sh`); naming the kernel's function in `jit.rs` beside `CHECK_STACK` would need that guard widened, which was not done.
  Not covered: a sample that recurses past what 64 MiB holds in `eval`, which still ends the process (`eval` is not wrapped in the kernel's `grow`); the call of a declined term, interpreted on the calling thread (`PARKED.md`, "The interpreter overflows the native stack at depth"); the cost of the segment for an install from a thread without the room, a fiber of 64 MiB committed whole on Windows.
- **The built short-thread path, timed, and the gap test on a quiet machine** (2026-12-24; `docs/runs/2026-12-24/b_built_timings.txt`, by `docs/runs/2026-12-24/scripts/b_run.sh` with `patches/b_probe.patch` on 4710fd58, release; runs `2026-12-24-b-win-release` at 32% load and `2026-12-24-b-wsl-release` at 87%, neither timed under a lease, each case run twice; ranges are over those; the two runs started 11 s apart, so each load figure includes the other's build, and the load while the cases ran was not read). In the probe every engine is built on a 256 MiB thread (a limit of about 128 MiB), so it has a second instance.
  - A burst of 2000 shallow calls (depth 0 to 49) of an installed term, a call: 0.20 to 0.26 microseconds direct from a thread with room and 0.20 to 0.37 on the second instance from a thread of about 1000 KiB on Windows (0.30 to 0.37 and 0.31 to 0.35 under WSL2); on wasmtime's fiber from a thread under 600 KiB, 27 to 32 on Windows and 0.49 to 0.56 under WSL2; `eval` 9.8 to 11.8 and 10.8 to 13. So the fiber is about three times `eval` for these calls on Windows, as the spike read, and about 140 times the direct call; under WSL2 it is under a twentieth of `eval` and about 1.6 times the direct call (wasmtime keeps the fiber's stack with the store on Linux and makes a fiber for each call on Windows; that this is the whole difference is not tested).
  - The floor limit answers to depth 32722 (32736 under WSL2) in 78 to 97 microseconds. One level past it the call is run again on the fiber: 0.39 to 0.61 ms on Windows, 0.11 to 0.15 under WSL2. At 3 million levels the rerun is 83 to 94 ms on Windows against 44 to 48 direct and 78 to 80 on the fiber alone (inferred from those: the fiber alone is 30 to 36 ms over direct, of the rerun's 35 to 49, and the first attempt costs what one level past the limit does, under a millisecond, so 5 to 14 ms is explained by neither; why the fiber is slower at depth there is mostly answered in the next bullet), and 54 against 45 to 56 and 49 to 57 under WSL2.
  - A diverging call: 129 to 150 ms by each way in on Windows (40 the second time on the thread with room; 132 to 146 the second time by the other two, no faster), with commit up 128 MiB on the thread with room and under 1 MiB by the other two; 88 to 116 ms under WSL2, 38 to 47 the second time by all three, resident memory up 128 MiB by all three.
  - A first call, which installs: median 8.1 to 9.1 ms from a thread with room (no segment), 9.4 to 10.3 from a short one and 8.6 to 9.6 from a tiny one (both on the 64 MiB segment) on Windows, over 12 terms, with single installs from 5.2 to 14 ms over the three arms; 6.6 to 10.2, 9.1 to 10.2 and 10.2 to 11.4 under WSL2, with single installs from 6.1 to 17. The segment's cost is not separable from that spread. The first call of an installed term from a short thread, which builds its second instance, takes a median 0.29 to 0.32 ms on Windows and 1.1 to 1.4 under WSL2 over those 12 terms (0.22 to 0.89 and 1.0 to 1.6 singly), and 0.51 to 0.63 and 1.7 to 1.8 for the first such term of a process.
  - The gap test with the machine quiet (run `2026-12-24-b-win-gaps-timed-4`: under the CPU lease, total load 13% and the two timing CPUs under 5% when it started, after three refusals; Windows only, two rounds). The first compiled call after a gap of 5 ms takes 4.2 to 13 microseconds against 0.20 to 0.30 back to back (9.5 to 13 in seven of the eight cells of the four kinds of wait and two rounds), the page chase 8.7 to 39 against 2.0 to 2.2, the register-only loop 0.73 to 1.0 against 0.64 to 0.75, and the second call 0.34 to 0.55 against 0.20 to 0.29. In the two loaded runs above the same cells read 11 to 21 on Windows and 20 to 31 under WSL2 for the call, which overlaps the quiet run on Windows. So the slow first call after a gap was there with the machine quiet, in these two rounds; the loaded runs read higher in most cells, but they differ from this one in more than load (no lease, another affinity, another system). Nearly every 5 ms gap held a late clock read (the 4 of 300 without one in one cell were followed by a call of 0.53 microseconds), so whether an uninterrupted gap of that length is slow, and what evicts, were untested here; the next bullet narrows it.
- **On Windows the fiber at depth costs its stack's pages faulted in each call; the slow call after a gap follows an interruption of the thread, and is mainly neither the thread changing CPU nor, as far as tested, address translation** (2026-12-24; `docs/runs/2026-12-24/c_fiber_gap.txt`, by `docs/runs/2026-12-24/scripts/c_run.sh` with `patches/c_probe.patch` on dc3d8f84, release; runs `2026-12-24-c-win-release`, `2026-12-24-c-wsl-release`, `2026-12-24-c-win-cpu`, `2026-12-24-c-wsl-cpu`, at 22 to 84% load when started, none under a lease, each case run twice; the Windows and WSL2 run of each pair overlapped in time, so each ran under the other's load, and the loads read include the other's build).
  - The fiber at depth (the question the bullet above left). At 3 million levels on Windows a call on the fiber takes 11744 or 11745 page faults every time; a direct call on a thread that has not made one takes 11740 or 11741, and on a thread that has, none. The times follow: a median 65 to 67 ms on the fiber, 60 to 61 direct on a new thread each call, 34 to 38 direct on one thread. At 30 thousand, 300 thousand and 1 million levels the fiber and the new thread are equal to within 9 faults (117 to 126, 1174 to 1177 and 3913 to 3917 over both arms). So most of what the fiber costs at depth on Windows is its stack's pages, faulted in at every call (inferred from the equal counts: about 2 microseconds a page by the difference of the times, and a thread's own first deep call costs the same); the fiber is still 5 to 6 ms slower than a new thread at equal faults (2.5 to 3.6 by best of 7), which this does not explain (the next bullet bounds it: the new thread's stack is freed outside the time read here). This probe's times are 11 to 13 ms under the bullet above's for the same calls (65 to 67 against 78 to 80 on the fiber), not reconciled; load is the guess. Under WSL2 the fiber faults on its first deep call only (7814 or 7816 faults against 11719 to 11723 for a new thread's direct call, then none), and after it the medians are 38 ms against 40 direct in one round and 62 against 55 in the other (at 84% load).
  - The gap by pages. The page chase is now 256 dependent reads of 256 cache lines laid three ways: in 4 pages (16 KiB), in 64 pages and in 256 pages; under WSL2 a fourth lays them at 256 page offsets of a region the kernel gave as one huge page (`madvise` returned 0 and `AnonHugePages` rose by 2 MiB; on Windows the fourth is a second region of small pages, a replicate, which reads up to 1.7 times off the third). Back to back the 4-page chase takes 0.18 to 0.32 microseconds and the 256-page one 0.78 to 1.9 over all four runs. After 5 ms the 4-page chase takes 1.7 to 22 microseconds (3.1 to 22 but for one cell), and under WSL2 the huge page reads as the 256 small pages do (27 to 71 against 25 to 66 spinning, 27 to 33 against 30 to 31 sleeping). So lines that share four pages go cold too, and translation is not shown to be the cost. It is not excluded as a part: the 4-page chase is below the 256-page one in most 5 ms cells (pinned under WSL2, spinning: 3.1 and 6.0 against 24 and 19), four cold walks under a hypervisor may cost microseconds, the huge page changed nothing back to back either (so nothing shows it removed a walk; under WSL2 the host's page size also counts), and the 256-page layout puts every line in one first-level cache set, which the 4-page one does not.
  - The gap by CPU. The thread's CPU is read before the gap and after the first probe (a move and return is not seen). Left free on Windows (inside the run's ten CPUs) the thread changes CPU in 33% of 5 ms spins and 55% of sleeps; under WSL2 in 13 of 16800 gaps, of virtual CPUs, which the host can move unseen. At 5 ms a call after a move reads 1.03 to 1.15 times a call after no move (10.6 against 9.7 to 10.0 microseconds spinning), and pinned to one CPU (the one it was on, after the free arm, in the same thread) the first call is as slow as free when spinning: 8.8 to 10.9 microseconds on Windows against 10.1 to 10.2, and 6.0 to 6.5 under WSL2, against 0.16 to 0.32 back to back; sleeping, the two rounds disagree both ways (free 3.2 and 10.1, pinned 10.6 and 4.5 on Windows). So a move is not the main cause at 5 ms. At shorter gaps it adds: after a 1 ms spin a call after a move reads 1.8 to 3.9 times one on the same CPU (n 24 and 32), after a 1 ms sleep 1.4 to 1.6 (n 168 and 288).
  - The gap by interruption. Of the Windows 5 ms spins that had no clock read over 3 microseconds late, the call after them took 0.33 and 0.32 microseconds (n 9 and 22 of 400 in the two rounds), as back to back (0.35 and 0.30); every slow reading at 5 ms is from a gap with a read over 3 microseconds late. At 1 ms a late read adds 15 to 45% within a round (pinned: 1.4 to 2.7 against 1.0 to 2.3), and a gap with no read even 0.3 microseconds late read 1.9 microseconds in one round and 0.49 in the other against 0.30 to 0.35, so the shorter gaps are not settled, and the classes are small and uneven there. How late the reads were is not recorded, a sleep has no such reading, and what ran in the interruption (another thread, an interrupt handler, the hypervisor) is not looked at. One cell moved tenfold between the two rounds of one run (the 4-page chase after a 5 ms spin, 17 and 1.7 microseconds) while the call beside it did not (2.3 and 2.0); not explained. Next test: record each gap's longest late read and the thread's context switches across it (`GetThreadTimes` or the switch count), and bin the first call by those.
- **The fiber's last milliseconds are of the size of a stack's freeing, wasmtime cannot keep that stack on Windows, and within a gap the call after it is slower the longer the gap's longest interruption** (2026-12-24; `docs/runs/2026-12-24/d_fiber_gap_longest.txt`, by `docs/runs/2026-12-24/scripts/d_run.sh` with `patches/d_probe.patch` on 97f98e3e, release; runs `2026-12-24-d-win-release` at 11% load and `2026-12-24-d-wsl-release` at 10% when started, one after the other, not under a lease, each case run twice; the two platforms' compilers differ, rustc 1.102 and 1.97).
  - The fiber against a new thread, whole. The bullet above timed a new thread's direct call alone; its stack is freed after, when the thread ends, while a fiber is made and deleted inside the call. Timed from before the thread is made to after it is joined, a direct call at 3 million levels on Windows takes 57.1 and 43.2 ms in the two rounds against 56.7 and 41.7 on the fiber (the call alone 48.4 and 39.6, so 8.8 and 3.6 ms for the making and freeing, of which 0.12 is there at depth 10). At 1 million levels the two agree in one round (17.1 against 17.4) and not the other (12.0 against 15.1). So at 3 million levels the fiber's time is within 1.5 ms of a new thread's with its stack's making and freeing, in two rounds that themselves differ by 14 ms; that the freeing is the part is a reading (it is not timed apart, and `DeleteFiber` is not timed at all). Under WSL2 the fiber, after its first call, takes no fault and runs in 24 ms against 38 to 39 for the new thread whole (35 for its call alone) at 3 million levels.
  - Keeping the stack. wasmtime 42.0.1 cannot on Windows: its `FiberStack` there is a size and nothing else, `Fiber::new` calls `CreateFiberEx` and its drop `DeleteFiber`, and `from_custom` and `from_raw_parts` return `ERROR_NOT_SUPPORTED` (`wasmtime-internal-fiber`, `src/windows.rs`); a fiber is made for each call (`make_fiber_unchecked` under `on_fiber`, wasmtime's `src/runtime/fiber.rs`), and the store's kept stack (`last_fiber_stack`) holds that size there. Only the default on-demand allocator was read. A kept stack on Windows would be a fiber or thread of tatic's own, which z1 and b1 decided against (`PARKED.md`, "A short thread's calls cost a second compile and instance").
  - The gap by its longest interruption. 2000 spins a cell of 1, 2 and 5 ms, free and then pinned (to the CPU the thread was on: 6 and 2 on Windows in the two rounds, 2 and 7 under WSL2, so pinned differs from free in CPU and in order too), each spin's first probe binned by the spin's longest step between two clock reads. Within a cell the first compiled call is slower in the bins of longer steps: in every WSL2 cell, and in the Windows cells but for three pairs of neighbouring bins. Pooled over the cells where a bin has 30 spins or more, in microseconds (back to back 0.17 to 0.35): on Windows 0.24 to 0.38 after a longest step of 1 to 3 microseconds, 0.48 to 1.9 after 3 to 10, 0.62 to 5.4 after 10 to 30, 2.2 to 6.8 after 30 to 100, 3.6 to 10.7 after 100 to 300, and 5.6 to 13.1 after one over a millisecond (three pinned cells); under WSL2 0.86 to 1.2 after 3 to 10, 0.90 to 2.0 after 10 to 30, 1.4 to 10.4 after 30 to 100 and 7.5 to 15.6 after 100 to 300 (four cells of 34 to 40 spins). The pooled ranges overlap, and at one bin the call is slower after a longer gap (WSL2, 10 to 30: 0.90, 1.2 and 1.7 after 1, 2 and 5 ms), so the longest step stands in for what was not recorded, the number and the total time of the interruptions, and the gap's length counts beside it. What does not fit on Windows: spins of 1 ms with no step over 0.3 microseconds read 0.40 to 1.15 and those with a longest step of 0.3 to 1 read 1.3 and 2.1 (two cells), both above the 1-to-3 bin of the same cells. The 4-page chase rises the same way in every WSL2 cell; on Windows five of its cells do not rise bin by bin, and one pinned 5 ms cell read 19 to 25 in every bin while the call in the same cell rose from 1.9 to 13, so for the chase on Windows the step does not order the cost.
  - What interrupts. Under WSL2 the thread had no context switch in 99.15% of spins (`getrusage` of the thread across the spin and the probe; 98 to 99% at 5 ms), and the call after such a spin of 5 ms still took 1.3 to 3.5 microseconds against 0.18 to 0.26 back to back: a slow call there does not need another thread of the guest to take the CPU. That count does not see interrupt handlers, the host taking the virtual CPU, or a neighbour evicting lines with no step at all; none is excluded and none told apart. On Windows no switch count is read. Steps of 3 microseconds or more are in about half the 1 ms spins and in 72 to 100% of the longer ones; steps over a millisecond, long enough to be another thread's turn, are in at most 0.5% of free spins and under 2.1% of pinned ones but for four pinned cells (14 to 30% at 5 ms in one round, on CPU 6, and 15 to 24% at 1 ms in the other, on CPU 2). The thread changed CPU in 6, 11 and 22% of free spins of 1, 2 and 5 ms on Windows.
  - Load. Under WSL2 the median first call after a 5 ms spin follows the load the runs started at: 13 to 20 microseconds at 84%, 5.3 to 6.9 at 28% (both in the bullet above's runs) and 1.3 to 3.5 here at 10%. On Windows it does not: 2.0 to 7.9 here at 11%, 2.0 and 2.3 in one test of the bullet above at 22% and 8.8 to 10.9 in another at 25%, and 4.2 to 13 in the quiet run under the lease. Not controlled either way.
- **In one traced run on Windows under load about two thirds of a gap's late steps are another thread's turn; the call after a gap is slower the more late steps the gap had; a busy neighbour is not settled** (2026-12-24; `docs/runs/2026-12-24/e_gap_switches_neighbour.txt`, by `docs/runs/2026-12-24/scripts/e_run.sh` with `patches/e_probe.patch` on b9f22e1b, release, Windows only; runs `2026-12-24-e-win-release`, 21 minutes, at 27% load when started, and `2026-12-24-e-win-size` at 99%, a game running; load during the runs was not read; not under a lease, three timed tries were refused at 88 to 100%).
  - Switches from a kernel trace (one run, no row in `docs/runs.md`; the switches tallied by `docs/runs/2026-12-24/scripts/e_trace_switches.py`, whose header has the commands). 3000 spins of 5 ms pinned to CPU 4 at 90% load: the spin saw 38375 steps of 3 microseconds or more between two clock reads (21436 of 3 to 30, 13118 of 30 to 300, 1432 of 300 to 1000, 2389 over a millisecond), and the trace has 25732 switches away from the thread in the test's 19.26 s (13566 away for 3 to 30 microseconds, 7610 for 30 to 300, 1493 for 300 to 1000, 2560 for over a millisecond, 503 for under 3), all but 13 with the thread still ready to run, a thread of the game next in 17273. A step and a time away are not one quantity (a step holds the switch's own cost and can span two switches), so the match is by count: about two thirds of the late steps are another thread's turn (61% of those of 3 to 300 microseconds), those over 300 microseconds all are (4053 switches against 3821 steps), and about 13 thousand steps of 3 to 300 microseconds have no switch; what those are is not in the trace (interrupt handlers, deferred calls and the hypervisor taking the CPU are all open). The thread was away 10.8 s of the 19.26, and the median first call read 34 microseconds.
  - Switches read by the probe. The thread's count from the system's process list takes 13 ms a read, so each spin follows a long system call and three calls to warm the probe again, and the count covers those, the spin and the probe: a different condition from the bullet above, and a poor instrument. The pinned cells are on CPU 0 in one round and CPU 6 in the other and differ widely (597 of 2000 spins with no switch in one 1 ms cell on CPU 6, 1 to 4% in the other 1 ms cells). 2066 of 48000 spins had no switch; the first compiled call after them read 0.46 to 3.3 microseconds, after one switch 0.62 to 8.9 and after two or more 1.3 to 12.6, not falling in 11 of 12 cells (4 of which have two groups only).
  - Count of the late steps (taken in the spin alone; groups of 30 spins or more). The first compiled call is slower the more steps over 3 microseconds the spin had, in 11 of 12 cells: 0.49 to 2.3 after none, 0.74 to 3.6 after one, 2.4 to 10.8 after two or three, 6.2 to 12.4 after four to seven. It holds with the longest step kept under 30 microseconds, in 12 of 12 cells, 6 of which have two groups only (0.49 to 2.3, 0.68 to 3.5, 1.5 to 9.8, and 4.1 to 11.5 in 5 cells), so the number of interruptions counts apart from the longest; for the 4-page chase that is 10 of 12. By the total of the steps over 0.3 microseconds the call rises in 8 of 12 cells, three of the four failing at the lowest pair of groups: not a test of count against total.
  - The clock is not enough. At 99% load 512 steps on registers alone read 0.75 to 0.88 microseconds back to back and 1.1 to 1.4 after a 1 ms spin, 1.3 to 1.8 times, which a lower clock could give; the compiled call went from 0.23 to 0.36 to 5.7 to 18, 16 to 80 times, which it could not. The rest is state the gap loses (caches, predictors; not told apart).
  - A neighbour, not settled. At 99% load the call after a 1 ms spin with no step over 0.3 microseconds still read 3.0 to 6.9 microseconds (the six cells of 30 such spins or more; 0.40 to 1.15 in the bullet above's run at 11%), so under load a call is slow after a gap whose spin was not interrupted (an interruption inside the timed call is not excluded). With one thread of the probe's own pinned beside it (probe on CPU 4; CPU 5 taken as its core's other CPU, not checked; CPU 6 as another core; in the 27% run, its load by then unknown): spinning on registers on CPU 5 the call after 1 ms read 1.8 and 3.7 microseconds, reading through 64 MiB there 11.2 and 9.4, spinning on CPU 6 5.5 and 10.0, reading through 64 MiB there 13.8 and 12.4; but with no neighbour the four arms read 4.9, 3.2, 0.75 and 16.2, a drift as large as any arm's effect. A neighbour on CPU 6 reading sets of 256 KiB, 4 MiB and 64 MiB (at 99% load) read 10.3 to 18.4 against 5.9 to 14.8 with none; it rises with the size in both rounds, but the arms ran in order of size, so that is not told from drift. This needs a quiet machine; not run under WSL2. The next bullet reruns it with the arms in three orders, loaded and under the lease.
- **A neighbour reading through 64 MiB slows the call after a 1 ms gap, on the same core or another; one spinning on registers is not shown to; the late steps with no switch are not shown to be more than the thread's kernel time** (2026-12-24; `docs/runs/2026-12-24/f_neighbour_orders.txt`, by `docs/runs/2026-12-24/scripts/f_run.sh` with `patches/f_probe.patch` on 0c21bd52, release, Windows only; run `2026-12-24-f-win-loaded` at 27% load when started with no lease, then `2026-12-24-f-win-timed-4` under the CPU lease, 24% total when it was let in, after three tries refused for load; the lease's check covers CPUs 8 and 9, not 10; one process each, three arms a kind).
  - The test. The probe pinned to one CPU, and beside it one thread of its own, pinned to the core's other CPU or to another core's (8 with 9 and 10 under the lease, 4 with 5 and 6 in the loaded run; those pairs are the system's core masks, read apart from the test), spinning on registers alone or reading through 64 MiB a line at a time in order (one size, and a pattern a prefetcher follows). Four arms in three orders, a no-neighbour arm before each and after the last, 600 spins a cell; medians in microseconds, the first compiled call after a 1 ms spin unless said.
  - Reading through memory. The loaded run is the cleaner: the call read 9.0, 12.9 and 11.8 with the reader on the same core and 8.6, 8.5 and 12.3 with it on another, against 3.0 to 7.1 over the fifteen no-neighbour arms. Under the lease 5.8, 8.0 and 7.5, and 3.5, 4.9 and 5.0, each above both no-neighbour arms beside it, by as little as 1.4 times; those arms drift (0.34 to 5.4, neighbours in time up to 2.4 times apart, the third order high in every arm), so there the claim rests on the pairs. The 4-page chase is plainer: 10.4 to 11.7 and 16.1 to 18.9 under the lease against 0.45 to 5.5 with none. For the call it holds in the spins with no step over 0.3 microseconds (same core 5.3 to 7.0, another core 3.1 to 3.9, 117 to 242 spins a cell; none 0.20 to 2.5, 3 to 256 spins), so the reader costs the call with no interruption of the spin (one inside the timed call is not excluded). Back to back the call was no slower beside a reader (the bullet above's run, 0.25 to 0.35 against 0.17 to 0.37 with none): the cost needs the gap. How a reader on another core does it is not explained here (the core's own caches are not shared with it), and the clock's speed beside a reader was not tested.
  - Spinning on registers. Under the lease the call read 1.3, 0.77 and 5.7 on the same core and 4.9, 0.34 and 2.3 on another: two of the six above both no-neighbour arms beside them, one below both; in the spins with no step over 0.3 microseconds they read as none does (0.23 to 2.2). The bullet above's run had a spinner on another core at 5.5 and 10.0, as high as its readers, with its own drift. In the loaded run a spinner on the same core made the call faster in all three orders (1.2, 2.1 and 1.3 against 3.0 to 7.1 with none; on another core 3.6 to 3.9), which fits the core's other CPU being kept from whatever else would run there; a reading, not tested apart.
  - After 5 ms. The readers' call is above both no-neighbour arms beside it in 6 of 6 arms in the loaded run (13.6 to 29.5 against 11.2 to 22.6 with none) and in 5 of 6 under the lease, where the ranges overlap (7.9 to 13.6 against 1.6 to 14.4).
  - The late steps with no switch (the bullet above's trace, of another test at 90% load; no interrupt or deferred-call events in it, which the trace task's fixed flags would have to add). The trace's sampled profile, a sample a millisecond, has 9403 samples of the thread on CPU 4 in a window of the test's 19.26 s ending at the last sample (with the 10.8 s away that is 0.9 s more than the window: not reconciled), 149 of them in the kernel: about 50 in interrupt, clock and deferred-call functions (`KiDpcInterrupt` 20, `KiInterruptSubDispatchNoLockNoEtw` 14), about 70 in the switch path and the trace's own logging and stack walks (`SwapContext` 17), which the 25732 switches account for. So the thread's kernel time is about 0.15 s, 0.05 s of it in interrupt paths: 11 microseconds at most, and about 4 by the interrupt samples, for each of the 13 thousand steps. A sample shows where the thread was at a tick, not that the time belongs to those steps; the hypervisor's time is in no sample, and the steps being mostly its time fits as well. No step is matched to an interrupt.
- **Beside a neighbour on another core, only an in-order stream through 64 MiB clearly slows the first use after a 1 ms gap, and by 20 ms the gap costs the same with no neighbour; with interrupt events in the trace, half of all late steps are the trace's own sampling and under a third are left unnamed** (2026-12-24; `docs/runs/2026-12-24/g_neighbour_kinds_trace.txt`, by `docs/runs/2026-12-24/scripts/g_run.sh` with `patches/g_probe.patch` on 5bf052ad, release, Windows only, summarised by `docs/runs/2026-12-24/scripts/g_summary.py`; runs `2026-12-24-g-win-loaded`, `2026-12-24-g-win-pages-loaded` and `2026-12-24-g-win-loaded-2` at 27 to 35% load when started, probe on CPU 4, neighbour on CPU 6, no lease: `2026-12-24-g-win-timed-1` and `-2` were refused for load, so none of this is from a quiet machine). Each neighbour arm is read against the no-neighbour arm just before it, the kinds in three orders a run; values are medians in microseconds.
  - By what the neighbour does (two runs, 12 pairs a kind, half of them with a second register spinner of the probe's own on CPU 5, the core's other CPU). The 256 dependent reads in 4 pages after a 1 ms spin read 7.9 to 17.2 beside a neighbour reading 64 MiB in order, against 2.3 to 5.1 before it (12 of 12 above, by 1.8 times or more), and the call 3.6 to 10.4 against 1.6 to 3.5 (12 of 12). Writing 64 MiB in order is above in 11 of 12 (3.7 to 18.9). Reading 64 MiB at random lines is not shown to cost: with CPU 5 held the six pairs are within 0.9 to 1.2 times, without it 0.7 to 2.0. Reading 16 MiB in order is 1.1 to 1.6 times above in the six held pairs and above in 4 of the 6 others. Registers alone, 256 KiB and 4 MiB are within 1.6 times either way (one no-neighbour arm read 16.2). Back to back nothing moves in any arm: the reads 0.20 to 0.34, the call 0.18 to 0.39, and 512 register-only steps 0.68 to 0.92, so back to back the neighbour does not change the core's clock speed. After the 1 ms spin the register steps are 1.15 to 1.43 times slower beside the reading stream in 12 of 12 pairs, so the first use after a gap costs more there even with no data to read.
  - By the gap's length and the pages (two runs, three pairs a kind each). After a 20 ms spin the same reads take 15.3 to 23.6 with no neighbour and 16.3 to 22.3 beside any of the three (64 MiB in order, 64 MiB at random, 16 MiB in order): 60 to 90 ns a read, a miss to memory each, whoever is beside it. After 1 ms they take 1.9 to 9.0 with none and 8.3 to 17.3 beside the 64 MiB stream (6 of 6 above). So under this load a neighbour is not needed for the full cost. That the lines are lost over the gap anyway and the stream brings the loss forward is the reading that fits (inferred: the stream's 1 ms values reach the 20 ms ones only in the highest pairs). The same 256 lines laid in 64 and in 256 pages take 24.6 to 33.9 and 26.7 to 38.3 after 20 ms: about 10 more for 60 or 252 more pages, so the cost is mostly by line, not by page. The call after 20 ms is about 10 to 13 in every arm.
  - What this leaves. The cost follows how fast the neighbour moves memory, not how much of the shared cache it holds: the random reader holds as much and moves about a tenth as fast (not measured here), and 16 MiB, the size of this CPU's shared cache (a 7840U; not read from the machine here), costs little. That fits both lines pushed out of the shared cache sooner and slower misses beside a busy memory bus; the two are not told apart. Not explained: how the lines leave the core's own caches during a 1 ms spin in which no clock step was over 0.3 microseconds (those spins alone read 1.4 to 8.6 with no neighbour, and 16.3 once, against 0.2 to 0.3 back to back, and 8.3 to 17.1 beside the reading stream, so the two overlap). The whole probe, that spinner included, runs at below-normal priority (the wrapper's default), so other work can still take CPU 5.
  - The late steps named (session item k2; the trace task's kernel flags now include interrupt and DPC events; `docs/runs/2026-12-24/scripts/g_trace_steps.py` over the trace `trace_g.etl` in run folder `2026-12-24-g-win-pages-loaded`, with no row of its own in `docs/runs.md`; test `zz_g_d_for_trace`, 3000 spins of 5 ms on CPU 4 in 15.4 s, each step of 3 microseconds or more written with its time, the two clocks lined up by the thread's 40 longest times away, 31 of which agree on one offset). Of 27878 late steps, 4384 cover a time the thread was switched away (4519 such times, 95 under no late step), 1014 an interrupt or DPC on that CPU (958 of them a kernel DPC alone, 33 the disk's), 14047 a sample of the trace's own 1 kHz profile (median 16.3 microseconds, 309 ms in all) and 8433 nothing the trace logs (median 6.6, 90th centile 13.6, 102 ms in all, 0.7% of the run). So the 13 thousand unswitched steps of the earlier trace, which sampled the same way, were probably mostly the tracing itself (inferred, not recounted there). The 8433 fit the clock tick and inter-processor interrupts, which these events do not include, or the hypervisor; neither is shown, and a test for a 0.5, 1 or 15.6 ms period found none in them and only an uneven spread (about 1.7 times between tenths of a period) in the profile samples, which do come at 1 kHz, so the test cannot tell. The call after a gap with a switch in it is 11.7 (1349 gaps), after one with late steps and no switch 6.75 (1651); no 5 ms gap had no late step. The next bullet's trace with no sampling finds more unnamed steps, not fewer, which puts the count laid to the sampling here in doubt.
- **Under the lease the probe's reads beside a 64 MiB stream cost as if each line left alone were lost at about 0.6 a millisecond, and reading the lines again every 100 microseconds keeps them; half the late steps no trace event names come a millisecond after the one before** (2026-12-25; `docs/runs/2026-12-25/h_core_caches_trace.txt`, by `docs/runs/2026-12-25/scripts/h_run.sh` with `patches/h_probe.patch` on 1d9967ab, release, Windows only, summarised by `docs/runs/2026-12-25/scripts/h_summary.py`; run `2026-12-25-h-win-timed-5` under the CPU lease, probe on CPU 8, its core's other CPU 9, the neighbour on CPU 10, 30% total load when let in after four tries refused, and the lease's check does not cover CPU 10; run `2026-12-25-h-win-loaded` on CPUs 4, 5 and 6 at 100% load; one process each, three rounds a cell, medians in microseconds).
  - The test (`zz_h_core_caches`). The 256 dependent reads in 4 pages after a spin, with CPU 9 left alone, held by a register spinner of the probe's own, or held by one at time-critical priority; with no neighbour or one reading 64 MiB in order on another core; and the spin plain or reading the same lines again every 100 microseconds.
  - Under the lease, 1 ms. With no neighbour the reads take 0.70 to 1.10 after a plain spin in all nine round medians (0.23 to 0.27 back to back) and 0.21 to 0.33 after a spin that reads them again. Beside the stream they take 7.2 to 10.1 after a plain spin, the same in spins with no step over 0.3 microseconds (7.9 to 10.8), and 7.4 to 7.9 with the time-critical spinner on CPU 9: the reads are not shown to depend on what runs on the core's other CPU. After a spin that reads them again they take 1.20 to 1.38. The call is 2.8 to 3.6 beside the stream against 0.65 to 1.33; it is higher with a spinner on CPU 9 in all three rounds (3.3 to 3.6 against 2.8 to 3.1 with it free; 3.1 to 3.2 against 2.2 to 2.3 in quiet spins), and lower with one after 5 ms.
  - Under the lease, 5 ms. Plain: 16.5 to 19.0 beside the stream (the held spinner's three, 18.6 to 19.0, above the other six), 2.2 to 9.1 with none. Read again every 100 microseconds: 0.37 to 0.64 beside the stream, 0.21 to 0.31 with none. The last reading-again is about 0.1 ms before the spin's end at either length (the spin ends before it would read again), so beside the stream the same 0.1 ms left alone costs 1.2 to 1.4 after 1 ms and 0.4 to 0.6 after 5 ms; not explained.
  - A rate that fits (mine, fitted by eye to these three points, not tested further): each line lost independently at 0.6 a millisecond beside the stream, a lost line costing about 70 ns (the 60 to 90 of the bullet above), gives, with the 0.25 the reads take back to back added, 1.3, 8.3 and 17 for 0.1, 1 and 5 ms left alone, against 1.2 to 1.4 (the read-again spin of 1 ms), 7.2 to 10.1 and 16.5 to 19.0. The 70 ns is taken, not fitted; the 5 ms point only shows nearly every line lost; the 0.1 ms point is contradicted by the 0.4 to 0.6 of the read-again spin of 5 ms; and the 1 ms range alone allows 0.5 to 0.8. So this is one point with two that do not contradict it. A stream of the order of 10 GB a second (not measured) passes a 16 MiB shared cache (this CPU's size, not read from the machine here) about that often, so the lines behave as if they were kept only as long as the shared cache keeps them, though they were just read on this core and nothing else ran there. The documented design keeps a core's own lines apart from the shared cache (from memory, not looked up), so the mechanism is not explained; that the 8 microseconds are page walks after lost translations rather than the lines themselves is not excluded, since reading again would repair both.
  - At 100% load (`2026-12-25-h-win-loaded`; at most 6 of 500 spins a round had no step over 0.3 microseconds, so the probe's own CPU was being taken as well). Plain after 1 ms: 17.1 to 24.0 with CPU 5 free, 14.9 to 19.5 held, 6.3 to 15.3 held at time-critical, and beside the stream 28.2 to 30.8, 18.2 to 25.8 and 14.3 to 16.5. Read again every 100 microseconds: 1.1 to 2.8 in 17 of 18 round medians (4.7 once) after 1 ms; after 5 ms 11 of 18 are 12.9 to 27.5 and 7 are 2.2 to 4.9, the spin there being interrupted in every case. So at this load a time-critical spinner on the core's second CPU goes with about half the cost beside the stream (14.3 to 16.5 against 28.2 to 30.8), which fits other work there costing (inferred), and reading again keeps the lines over 1 ms.
  - The neighbour tests again, under the same lease after the test above (session item m2; kinds and pages as in the bullet above, `docs/runs/2026-12-24/scripts/g_summary.py`). The no-neighbour arms are lower and wander more (the reads after 1 ms 0.46 to 15.4). The 64 MiB reader is above the arm before it in 8 of 9 pairs (4.6 to 10.9 against 0.46 to 13.5); the random reader is within 1.33 times with CPU 9 held (with it free 4.8, 2.2 and 4.4 against 2.6, 3.1 and 15.4) and reads 0.8 to 1.2 against 0.5 to 0.6 in the pages test, a rise of 0.15 to 0.64 where the 0.06 a millisecond of a reader a tenth as fast would give about 1; 16 MiB is above in 4 of 9 pairs for the reads (the three with CPU 9 held among them) and 7 of 9 for the call. After 20 ms the reads take 8.7 to 18.5 with none and 13.9 to 17.4 beside a neighbour, above the arm before in 8 of 9 pairs (the no-neighbour arms fall over the rounds, 13 to 18 early and 9 to 14 late): the bullet above's "the same with no neighbour" does not hold here, which fits it having been that run's load (inferred).
  - The late steps with no sampling in the trace (session item m4; the trace task's new mode `xperfquiet`: context switches, interrupts and DPCs only; `docs/runs/2026-12-24/scripts/g_trace_steps.py` over `trace_q.etl` in run folder `2026-12-25-h-build`, whose row in `docs/runs.md` is the build's; not under the lease; 3000 spins of 5 ms on CPU 4 in 15.7 s on a busier machine; the clocks lined up from 20 of the 40 longest times away, a weaker agreement than before, but 9968 of the 10317 times away then lie under a late step). Of 23556 late steps, 9478 cover a time away, 1354 an interrupt or DPC, and 12724 nothing logged (median 8.2, 90th centile 19.6, 132 ms in all, 0.8% of the run): more than with sampling on, so they are not the profile sampling; the trace still logs every switch, interrupt and DPC. That the count rose from 8433 while the late steps in all fell only from 27878 puts the bullet above's 14047 "profile sample" steps in doubt as well: a sample falling inside a step does not show the sample caused it. Of the 12723 times from one such step to the next, 6896 (54%) are 0.9 to 1.1 ms and 1459 are 0.4 to 0.6 ms, with smaller groups near 1.5 and 2 ms: about half follow a 1 ms period, which fits the clock tick, an interrupt these events do not include (inferred from the period alone; the step ends are not in step with a fixed 0.5, 1 or 15.6 ms clock, the tenths of a period differing by 1.3 to 1.4 times at most). The call after a gap with a switch is 12.8 (1949 gaps), after one with late steps and no switch 5.95 (1049), after the two gaps with no late step 0.78 and 0.88.
