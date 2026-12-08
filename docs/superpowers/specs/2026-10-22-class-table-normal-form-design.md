---
status: done
---

# The learned class table as the rewriter's normal form

Date: 2026-10-22; revised 2026-10-23 for phase 2 (decisions 8-11, §5, §9, §10) and again while planning it (§9's phases, `collapse`, §10's list). Evidence: `docs/tier-cycle.md`, "Canonical forms: hand-coded or learned" (the options; this is c),
"A learned table of representatives: the probe", "The table with `lt` as a second sort, its proofs, and smaller keys",
"How much random testing is worth" and "A key refined by counterexamples" (runs `2026-10-22-class-table`,
`-class-table2`, `-claim-calibration`, `-key-refine`). Roadmap goal 2 ("A kernel that improves itself"); candidate 4 in
`docs/learned-vs-fixed.md`.

## Why

A table of class representatives, learned by enumeration, makes held-out laws meet with no rules. Terms over x, y, z, 0
and -1 are enumerated by size from representatives only. Each term is keyed by its values on a set of inputs and its
sort, and the first (smallest) term of a class is its representative (decision 7 refines this). Each node of a law is then replaced, bottom-up, by
its class's representative. The table built to size 9 under a key of 316 learned inputs (without `shr1`):

- meets 189-200 of 200 of each family's held-out laws at sizes 9-13 (add3, sbo3, mix3, cmp3d) and all 15 laws the ref
  library's join left at 20000 visits; the ref library at a visit budget of 1000 meets 153-198;
- does so through 3203 distinct replacements, every one proved at width 4 and kernel-checked (2820 by `add_tree_law`,
  383 by `bitwise_law_k`, about 20 ms each);
- builds in about 1.5 s, against 10.8 s for a key of every width-3 and width-4 input (4608 inputs).

With `shr1` in the table (decision 3) and parse-first representatives (decision 7), the key is 387 inputs (262 at
width 8, 125 at width 4), the table 341740 classes, a build 1.6-1.9 s, and the same held-out laws meet through 3187
replacements, all proved (2804 by `add_tree_law`, 383 by `bitwise_law_k`; runs `2026-10-23-class-mem-shr1-b`,
`-class-rep`).

The key is learned too. Starting from the 8 tuples of 0s and 1s, 16 rounds of refuting a sample of the merges it
proposes and adding a refuting input converge to those 316 inputs (52 s), or to 387 with `shr1` (16 rounds, 27 s). The table
is a learned replacement for parts the rewriter now fixes by hand, the most load-bearing of which is the operand order
(ablating `comm`: M 106 to 880, `docs/tier-cycle.md`'s ablation table, summarised in `docs/learned-vs-fixed.md`).

## Decisions (2026-10-22)

1. **What persists: the learned key, in the repo.** A key file of about 387 inputs (a few KB) sits beside the code like
   `PROMOTED`: learned once, then frozen. Each process builds the table from it once, when first used (about 1.7 s; a
   sweep's workers are long-lived, so once per worker). A command regenerates the file (§2). Caching the built table is
   parked (`PARKED.md`, "Cache the built class table"). Rejected: refining in every process (31-52 s each); classes made
   lazily, without enumeration (a class's representative would depend on the order terms are seen).
2. **M does not count the table's proofs.** M stays the number of laws that need a whole-term machine proof. The
   distinct table replacements proved are counted apart, as a learning cost, like the proofs of mined rules.
3. **`shr1` enters the table** as a unary operator: enumerated with its ignored second operand fixed to `0`. Looked up
   by value, any `shr1(a, b)` then maps to the representative. Its replacements are proved over atoms (2026-10-23,
   after most turned out to have no prover, §3): each subterm the machine refuses (a `shr1` node) becomes a fresh
   variable on both sides, one mechanism for every operator the machine lacks. Rejected: keeping `shr1` and letting
   decision 6 drop its unprovable classes (most would be dead weight in memory); taking `shr1` out of the table.
4. **Size 9.** Larger tables (size 11 under a 64-input key: 4M classes, capped, 8.6 s) are a later measurement.
5. **Phase 1's place in `prove_eq`:** after the truth-table and per-position steps (cheap decisions), before
   `shr_mask_eq` and the join.
6. **A replacement that fails its proof in a run is not used.** The node is treated as if its class were unknown, and
   the pair is reported, for the next regeneration of the key file. The key never changes during a run. Rejected:
   adding the refuting input to the process's key mid-run (the first form of decision 1). That would change normal
   forms partway through a task, and threads that share a process would see the change at different points, so a run's
   results would depend on timing.
7. *Superseded 2026-12-08: a class's representative is now its least member under a declared order in the first stage of `classes.rs#STAGES` that reaches it; the displacement is deleted (`docs/superpowers/specs/2026-12-08-staged-class-table-design.md`).* **A class's representative is its smallest member that `Machine::parse` takes**, else its smallest member
   (2026-10-23). Enumeration keeps the first member of a class unless a later member parses and the kept one does
   not. The signal is the prover's own (decision 3's), not a list of operators. A term the prover can parse then maps
   to a representative it can parse. On the held-out laws every replacement is then proved, as without `shr1`: 0
   unproved against 6, the same laws meet, and 796 of 341740 representatives move (run
   `2026-10-23-class-rep`). Replacements of terms that contain `shr1` are unchanged (about 12% of the sampled ones
   stay unusable); the end state is a prover that knows what `shr1` means (`PARKED.md`, "A prover that knows what
   `shr1` means"). Rejected: the smallest member provable equal to the rest, chosen at build time (a proof per merge,
   647795 merges at about 7 ms, about 75 min a build); falling back per pair to the next member at use time (classes
   keep their members).
8. **The laws mined after phase 2 come from table-seeded streams rotated over every set of two and three operators**
   (2026-10-23). Each stream seeds from the table's representatives whose operators lie in its set, grows them past the
   table's size, and keeps the laws the table leaves open; it replaces the hand-written family pools as the source of
   laws. On the gate the table already meets every law (`docs/tier-cycle.md`, "Phase 2 leaves the miner nothing to
   learn on the gate"), so mining needs laws past its domain. Measured: the 56 streams find about 22300 distinct open
   functions within two growths, about 20-24 per 1000 grown terms for pairs and triples alike, and one stream's larger
   budget mostly restates its functions (`docs/tier-cycle.md`, "Rotating over every operator pair beats the best pair"
   and "Triples match pairs per grown term"). Rejected: family pools (one law per function, capped by their size); the
   whole table as seed (its grown terms grow apart and few pair); one best set (2348 functions against 8847 for the 21
   pairs at the same budget). Growth uses the seeds' own operators, so a stream's terms stay inside its set; other
   operators in its laws' normal forms come from the table's representatives. Open: per-stream budget (the triples'
   yield rose faster than their budget).
9. **Phase 2's ablations are judged on laws past the table's domain** (2026-10-23). On the gate the table meets every
   law (M 377 to 0 in the spike), so every fixed part would look free there and be deleted. Each part is ablated alone,
   one switch per run, against a held-out set of decision 8's open laws, in this order: `promoted`; `assoc`, `tree`,
   `chain`; `comm`; `collapse`; `eq_truth`, `eq_pos`; phase 1's step. Rejected: the current gate (it cannot tell the parts apart);
   every part off at once, restoring what breaks (a break would not say which part pays).
10. **That held-out set is frozen fixture files** (2026-10-23), written once by an ignored command like
    `classes::regenerate_key`. It runs decision 8's 56 streams on a salt the mining streams never use, keeps the laws
    the table leaves open and that hold at width 8, and takes each size band's (11 and 13) first 1000 in the
    sequence's round-robin order over the streams, one file per band: close to even across the streams, short only
    where a stream has few laws in the band (a fixed quota per stream is option (b) below). Every ablation run then sees the same laws, and a change to growth code cannot move the
    baseline; the files are regenerated when the key file or the table's size changes. Parked as later options
    (`PARKED.md`, "Other ways to build the past-domain held-out set"): generating the set at run time from a held-out
    salt; stratifying it per stream instead of per size band.
11. **The families are replaced once phase 2 lands** (2026-10-23). The gate moves onto decision 8's streams and
    decision 10's held-out files, and the families are deleted with what only they used: `pool3`'s families (add3,
    mix3, sbo3, cmp3, cmp3d, u3, u3w), the per-family tuning tables `MINES` and `LOOPS`, `family_laws`, the reference
    libraries, the family baselines and the family fixtures (`docs/runs/2026-10-23/fixtures/held`). The gate's history
    breaks at that commit: M and CPU after it are compared with baselines measured fresh on the new gate, not with
    earlier rows. Docs and run scripts that name families stay as records. Rejected: keeping the families as a frozen
    regression check (a second law source, kept only as a test); deferring until after the ablations (two gates side
    by side).

## Design

### 1. One module: `tests/church_bv/classes.rs`

It holds the key, the table, lookup, normalisation with plans, and the replacements' verdicts. Interface:

- `Key`: inputs per width (tuples of three values), the operator set and the size, read from and written to the key
  file.
- `Classes::get() -> &'static Classes`: the process's table, built on first use from the key file (a `OnceLock`).
- `Classes::rep(&self, t: &Term) -> Option<Term>`: the representative of `t`'s class when the table knows it and it
  differs from `t`; `None` otherwise, including for terms over a variable other than x, y, z. Pure: no proof. The twin
  filter (§6) uses it, since a filter needs no proof.
- `Classes::step(&self, job: &mut Job, n: usize, k: usize, t: &Term) -> Option<(Term, PlanRc)>`: `rep(t)` when that
  replacement has a proof (§3), with its plan, `Plan::Law(kind, t, r, args)`, or the shared `Plan::Counting` in
  counting mode.
- `Classes::normalize(&self, job: &mut Job, n: usize, k: usize, t: &Term) -> (Term, PlanRc)`: `step` at every node,
  bottom-up, with `Cong` per node and `Trans` per replacement.

Lookup computes a node's key from its children's representatives through `ValueMemo`, the evaluator the screen uses.
The built table keeps only key hash to representative; the build's values (387 B per bit-vector representative,
246250 of them) are dropped when it returns. Under mimalloc with large OS pages off, as a sweep's children run, a
build peaks at about 215 MB and `mi_collect(true)` after it brings the commit to about 95 MB (from 4 MB): the allocator
returns the values, so they need no special storage. Build step 1 measures the commit after a build in a worker, with
and without that `mi_collect`, and keeps the call only if it pays. The probes' code
(`docs/runs/2026-10-22/patches/key_refine.patch`) is the starting point; the probes stay patches.

### 2. The key file

`tests/church_bv/class_key.txt`: a header line naming the operators in enumeration order and the size, then one input
per line (`<width> <x> <y> <z>`). A header that does not match the build's operators or size fails the process with a
message naming the regeneration command; no silent fallback. The regeneration command is an ignored test,
`classes::regenerate_key`, run like the driver's commands. It runs the refinement of run `2026-10-22-key-refine`: build,
sample 20000 merges, refute them, add one refuting input per merge not yet separated, and stop on a clean sample. Its
refuter also checks every width-3 input, which the probe's did not (merges wrong only at width 3 went unseen). The file
is written only when the loop stops on a clean sample.

### 3. Verdicts: only a proved replacement is used

A replacement `u -> r` is used only with a proof at the job's width `n` (4 in the loops, `miner.rs`'s `(n, nv, kv)`;
the probes proved all 3203 at width 4, and all 3187 with `shr1` and decision 7). Its verdict is decided on first use and kept in a process-wide map keyed by
`(n, carry cap, u, r)` (the context's `k` does not change a verdict; `tree_encoding` reads the carry cap):

- `Bitwise` when neither side has an `add` or `sub` and their truth tables agree (`bitwise_law_k`, which takes shifts);
- else `Tree` when `tree_encoding` finds a carry encoding (already process-wide, `TREE_ENCS`), the sides taken over
  atoms first: each subterm `Machine::parse` refuses (a `shr1` node) becomes one fresh variable, the same on both
  sides (decision 3);
- else unusable (decision 6), including a pair over `CARRY_CAP`.

The probe tried the encoding first and fell back to `bitwise_law_k` (`prove_checked`, then 383 carry-free pairs); the
truth table goes first here because it needs no search.

Compiling the plan's law goes through `shared_lemma` and `add_tree_law` as any `Plan::Law` does, so the lemma cache
shares its statement across a loop's processes. Counting mode decides the verdict the same way but builds no proof: it
runs the encoding search, so counting cannot claim a replacement that has no proof. That search is the cost to watch:
the probe's 20 ms each was search, proof and check together; how much is search, and how many new replacements a loop
touches, is measured in phase 1. `tree_encoding` does not take `shr1` (`Machine::parse` refuses it), so a `shr1`
replacement over `add` or `sub` has no prover as it stands: 4599 of 5265 sampled ones. Over atoms (decision 3) 4015
of those are proved; 584 (11% of the sample) are false over atoms or unproved, since they need what `shr1` means, and
are unusable (decision 6). With the smallest member as representative, 6 held-out replacements, `lt(1, s) =
lt(0, shr1(s, 0))`, were among them; parse-first representatives (decision 7) remove all 6 (`docs/tier-cycle.md`,
"`shr1` in the class table, its proofs over atoms, and a table's memory").

### 4. Phase 1: a step in `prove_eq`

After the per-position step, both sides are normalised by the table. If they meet, the step returns
`Trans(pa, Sym(pb))`; if not, the cascade goes on with the original sides (`shr_mask_eq`, the join, the machine
fallback). Ablation name `classes` while phase 1 stands alone; `eq_classes` from phase 2 on (§5). This is additive and measures the table on the real loop before anything is
removed.

### 5. Phase 2: the normal form

In `rewrite_uncached`, after a node's children are rewritten and before any rule, the node is looked up in the table
(the throwaway spike's shape, `docs/runs/2026-10-23/patches/phase2_spike.patch`):

- **known, and its own representative:** final; no rule is tried (a representative is a fixpoint of the table);
- **known, with a usable verdict (§3):** `step`'s replacement is taken, `Trans` after the node's `Cong`, and is final;
- **known, with an unusable verdict, or unknown** (over a fourth variable, or its key values match no stored class,
  as for most nodes larger than the table's size): rules act as today.

A node larger than the table's size whose key values do match a stored class is known too, and replaced only through
`step`'s verdict, which keeps that sound (`PARKED.md`, "The class table's lookup beyond its domain, and under one
lock"); being its own representative needs a node within the table's size.

This needs one new call, `Classes::lookup(&self, t: &Term) -> Option<Term>`: the representative of `t`'s class, `t`
itself included, when the table knows the class. `rep` becomes `lookup(t)` filtered to differ from `t`; both share the
one memo. Ablation `classes` now names phase 2, the normal form; phase 1's step in `prove_eq` is renamed `eq_classes`,
beside `eq_truth` and `eq_pos`, so decision 9 can ablate it alone. No table at all is `ABLATE=classes,eq_classes`; the
one test that sets `classes` today (`classes::prove_eq_closes_a_residue_law_by_the_table`) sets both.

Measured on the old gate by the spike: M 377 to 0, job CPU 451 to 26 s, wall 58 to 10 s, every served law proved; the
lookup memo stayed under 50000 terms and new verdicts under 2000 per process; no unusable replacement; largest
`peakproc` 609 MB against 555 (`docs/tier-cycle.md`, "Phase 2 leaves the miner nothing to learn on the gate"). The
memo stays unbounded (`PARKED.md`, "Bound the class table's lookup memo"); the new gate (§9) measures it on laws past
the table's domain, and that entry's trigger decides.

Then each fixed part the table may subsume is ablated alone by its existing switch (`ABLATE=...`), on the new gate
(§9, decision 9), in this order, and deleted with what only it used when removing it costs nothing:

1. the promoted rules (`promoted`);
2. the built-in `add` steps (`assoc`, `tree`, `chain`);
3. the operand order (`comm`, by `show()` text);
4. the built-in bitwise collapse steps (`collapse`);
5. the truth-table and per-position steps of `prove_eq` (`eq_truth`, `eq_pos`);
6. phase 1's step in `prove_eq` (§4, `eq_classes`), which phase 2 may subsume.

"Costs nothing" means: on salts 1-10 of the new gate, M on decision 10's held-out set, the loop's own M and job CPU
each stay within the A/A spread measured when the new gate's baseline is set. A part that still pays is
kept, with the measurement recorded in `docs/learned-vs-fixed.md`. Each ablation runs against the state the previous
ones left, so a later part is measured without the earlier deleted ones.

Done (2026-10-24; plan `docs/superpowers/plans/2026-10-23-class-table-ablations.md`, verdicts by work counts as in
`docs/superpowers/specs/2026-10-23-work-counts-design.md`): `promoted`, `assoc`, `comm`, `collapse`, `eq_truth` and
`eq_pos` pay and stay; `tree`, `chain` and `eq_classes` (phase 1, §4) were free and are deleted, so phase 2 is the
table's one step and `classes` its only switch. Numbers: `docs/tier-cycle.md`, "Ablations of the class table".

### 6. `ClassReps` is replaced

The law generator's twin filter (`search::ClassReps`) is a smaller, hand-built class table, keyed on every width-4
input, over leaves, two-leaf terms and a family pool's subterms. It moves onto `Classes::rep`; its twin key (renamings,
sides normalised below their roots, the root kept) stays. What the move loses: classes among pool subterms larger than
the table's size, and `ClassReps`'s fallback to a child of equal value (`add(t, 0)` to `t`) for nodes it does not know.
Nodes within size 9 lose neither. Twins found change, so the generator stage is measured again on cold loops before and
after (`docs/tier-cycle.md`, "The law generator on ref mines and warm loops").

### 7. Phase 3: mining on what is left

Mines see the laws normalised by the table, so mined rules target only what it leaves: on the new gate (§9), laws past
the table's domain. Measured there: rules mined, M, and the frontier (`ROADMAP.md`, v0.5) by law size.

Built (plan `docs/superpowers/plans/2026-10-24-class-table-phase-3.md`): held-out bands 15 and 17 beside 11 and 13,
and the gate's `bands` line, each band's free share and M under the loops' rules and under the table alone; the
baseline is in `docs/tier-cycle.md`, "The frontier on the gate".

### 8. Counts

`m.tsv` gains a column, the distinct table replacements proved in the batch (decision 2). Serve logs report the table's
build time and size once per process, and any unusable replacement.

### 9. The new gate: laws from the streams

Decision 8's streams become the loops' law source, and the gate runs on them.

- **`search::stream_laws(ops, salt, budget, levels) -> Vec<(Term, Term)>`** generalizes `grammar_sample` (the probe
  `search::open_law_counts`, `docs/runs/2026-10-23/patches/open_law_counts_table.patch`, is its starting point). Seeds:
  the table's representatives whose operators lie in `ops`. Growth: `levels` times, one leaf into one of the seeds'
  operators over two leaves (or `shl1`/`shr1` over one), padding dropped, about `budget` terms per level drawn by `salt`. Laws: grouped by
  width-4 values as `pool_conjectures` does, kept when the table leaves them open (normal forms differ) and they agree
  on the probe's 4096 width-8 inputs; refuted ones are dropped and counted.
- **The rotation:** every set of two and three of the seven bit-vector operators (56), at `budget` 20000 and two
  growths, the probe's settings. The 56 streams are generated once per sweep salt and interleaved round-robin into one
  sequence (`search::stream_sequence`, memoized per process); phase p takes its residue class at stride 4 (phase 0 the
  mines' extras, its first 1650 laws; 1-3 the loops'), so phases are disjoint and the streams cost one generation per sweep. Rejected: a salt
  per phase (3-4 generations per sweep, and phases can share laws). The per-family stride goes. The sweep names it `cold:streams`. Per-stream budget is decision 8's open question, measured
  once the gate stands.
- **The held-out files (decision 10):** an ignored command, `classes::regenerate_held`, run like `regenerate_key`,
  writes `tests/church_bv/held_11.txt` and `held_13.txt` (and bands 15 and 17 from phase 3, §7): each size band's first 1000 laws in round-robin order over
  the streams (decision 10) at a salt no loop uses. Each file's header names the key file's hash and the table's size; a mismatch fails with the
  regeneration message, as the key file's header does.
- **The gate script:** `scripts/streams_ab.sh` (`salts_ab.sh`'s shape): A/B per salt on `cold:streams`, plus M on
  the held-out files under each loop's final rules (the laws that still need a whole-term machine proof). Its baseline
  is an A/A on salts 1-10 at the commit that adds it, which also sets the spread decision 9's "costs nothing" uses
  (salts 1-10, as the ablations).

### 10. The families are deleted

Once the new gate stands (decision 11): `pool3`'s families, `MINES`, `LOOPS`, `served_by_loops` and the ref mines,
`family_laws`, the reference libraries, the family baselines, and `docs/runs/2026-10-23/fixtures/held`. Every other
caller of these moves onto `stream_laws` or is deleted with them; the plan lists each one from a grep. Known now:
`grammar_sample` and `grammar_laws` are replaced by `stream_laws` (it generalizes them), so the mines' extras
(`driver::Draw::grammar`, generated once per sweep) draw from it; the yield code's proposers `pool` and `stream`; the
warm starts from family libraries (`MINES_WARM`'s `pooled_<family>`); the families' tests.

Decided while planning (2026-10-23):

- **Stages:** only `cold:streams` stays. `mines`, `own`, `cross`, `pooled` and `mixed` go with their libraries, and with
  them the pooled stage's machinery (`library_sections`, `drop_units`, `joinability_units`, the miner's
  `RULEMINER_PREFS`/`RULEMINER_UNITS` phase). `WARM_RULES` on `loop_stream` stays as the generic warm start.
- **Two-variable sources stay:** `mul`, `shl`, `shr` and `lt` in `family_laws` (the miner's default, `soundness_sweep`,
  `scaling_sweep`). `family_laws` loses its pool3, `u3w` and shape-half branches; the loops take the streams through
  law files the driver writes from `stream_sequence`, not through `family_laws`.
- **Reference libraries** include the `RULESET` files (`scripts/data/{add3,mix3}_{mm,nl}_rules.txt`) and their switch,
  and `cmp3d_own_rules.txt` with `law_time`; `tools/runs`' arms move to `cold:streams` and `held_11.txt`.
- **Yield code:** `proposal_yield` is deleted whole (its other proposers train on family laws); `proof_cost_split` and
  `proposal_credit_report` then require `CHECK_LAWFILE`.

## Testing

- **Key file:** a written and re-read key is equal; a header with another operator set or size fails with the
  regeneration message.
- **Table:** built from the key file to size 5, it maps `sub(y, y)` to `0`, `add(x, 0)` to `x`, `xor(x, -1)` and
  `sub(-1, x)` to one representative (the cases of `ClassReps`'s test), `shr1(x, y)` to `shr1(x, 0)`, and
  `lt(0, shr1(x, 0))` to `lt(sub(0, -1), x)` (decision 7: both are size 5 and the `shr1` one is enumerated first).
- **Proofs:** every replacement the size-9 table uses on the held-out sets of run `2026-10-22-key-refine` has a
  verdict, and its plan compiles and kernel-checks (an ignored test, run at each phase).
- **Counting and compiling agree:** a law closed by the step in counting mode compiles to a checked proof.
- **Phase 1:** the step closes a law the join needs today, and `ABLATE=classes,eq_classes` restores the old answers (phase 1 was deleted in step 7, so the test now goes through `rewrite_plan` and `ABLATE=classes`).
- **Phase 2:** a law whose sides fall in one class meets in `rewrite` with no rule tried; a node over a fourth variable
  (unknown to the table) is still rewritten by a rule; `ABLATE=classes` restores the old answers (`classes,eq_classes` before step 7).
- **Tests on rule cycles:** five rewrite tests (`rewrite_cycles_are_cut`, `growing_rewrite_chains_are_cut`,
  `trace_index_agrees_with_touched_by`, `filtered_memo_entries_hold_under_an_extra_rule`,
  `memo_keeps_rewrites_cut_inside_their_own_call`) fail under the spike, since the table settles their terms before
  the rules cycle. They test the rules' cuts and memo, which act only where the table does not, so they run with
  `classes` ablated (`Setup::for_task` with `ABLATE`). `job::hidden_state_is_classified` failed under the spike only
  for its counter, a new static; phase 2 adds none.
- **Streams:** `stream_laws` is deterministic per salt; its seeds lie in its operator set; every law it returns is
  open under the table and agrees at width 8.
- **Held-out files:** re-read equal; a header with another key hash or size fails with the regeneration message.
  `held_out_replacements_prove` moves onto them when the family fixtures go (§10); their laws are open by
  construction, so it compiles each replacement's own law (`u = r`) to a checked proof instead of the laws that meet.
- **Gate, per step:** before the new gate stands, `docs/runs/2026-10-18/scripts/salts_ab.sh` (cold:cmp3d, A/B per
  salt; salts 1-5): M, rule agreement, job CPU and wall. From then on the new gate (§9, `scripts/streams_ab.sh`) on
  salts 1-5, and salts 1-10 for phase 2's ablations.

## Build order

Steps 1-8 are done (plans `docs/superpowers/plans/2026-10-23-class-table-normal-form.md`, `docs/superpowers/plans/2026-10-23-class-table-phase-2.md`, `docs/superpowers/plans/2026-10-23-class-table-ablations.md` and `docs/superpowers/plans/2026-10-24-class-table-phase-3.md`).

1. `classes.rs`: key file, table (with `shr1` and parse-first representatives), `rep`, verdicts and `regenerate_key`;
   generate the key file; the size-5 tests; the `shr1` verdicts and the commit after a build in a worker measured
   (§1).
2. Replace `ClassReps` with it; measure the generator stage.
3. Phase 1 in `prove_eq`; the gate.
4. Phase 2 in `rewrite` (§5): `lookup`, the switch renamed, the tests above; the old gate once, against the spike's
   numbers.
5. The new gate (§9): `stream_laws`, `cold:streams`, `regenerate_held` and its files, the gate script, the A/A
   baseline on salts 1-10, and the lookup memo's peak measured.
6. The families deleted (§10), every caller moved or deleted.
7. The ablations of §5, one at a time in its order, each gated, deleting what costs nothing.
8. Phase 3: the miner on the residue; M and the frontier.

Each step ends with `docs/tier-cycle.md` and `docs/learned-vs-fixed.md` updated.

## Risks

- **Counting-mode verdicts may be slow.** Each new replacement runs an encoding search; if loops touch thousands, the
  step costs more than the joins it saves. Phase 1's gate shows it (job CPU).
- **Memory per worker.** Every worker holds its own table, and a sweep runs several workers per lane. One build with
  `shr1` peaks at about 215 MB and keeps about 90 MB once mimalloc has returned the rest (§1; `docs/tier-cycle.md`,
  "`shr1` in the class table, its proofs over atoms, and a table's memory"). A worker's peak today is about 500 MB
  (`docs/tier-cycle.md`, "One screen memo and candidate index per process", its size in a sweep).
- **The key is not exact.** A clean sample of 20000 bounds wrong merges to a few in 20000 (at 95%); a wrong merge costs
  a failed verdict and that class's coverage (decision 6), never soundness.
- **Laws beyond the table's range** (more variables, larger roots) still need rules and the join; how much of a law's
  bulk the table normalises at larger sizes is measured, not assumed.
- **Normal forms change.** Mined rules, preferences and the promoted rules were learned under the old normal form; the
  gate's M compares whole loops, which re-mine, so rules will differ between arms.
- **The gate's history breaks** at step 5 (decision 11): M and CPU from then on are compared only with the new gate's
  A/A baseline.
- **Generating the streams costs time.** In the probe the 56 streams, every law normalized, took about 1.5-2 min. The
  sweep already generates its extras once per sweep (`driver::Draw`); the streams go through the same cache, and step 5
  measures what a sweep then pays.
- **Held-out laws may overlap the loops' laws.** Different salts can still draw the same law. `regenerate_held` reports
  how many of its laws salt 1's phases 1-3 serve (their first 300 laws each) and drops them from the files. The
  filter covers salt 1 only and exact matches only: other salts' loops may still serve a held-out law, or the same law with its
  sides swapped or its variables renamed. Either is the same for both arms of a gate, so it can lower held-out M but not favour an arm.
- **Laws past the domain may grow the lookup memo** beyond the spike's 50000 terms (§5); step 5 measures it against
  the parked entry's stop.

## Not in scope

- The belief layer (`ROADMAP.md`, goal 3).
- Tables over more than three variables, or beyond size 9.
- Caching the built table (parked, decision 1).
- The held-out set built at run time or per stream (parked, decision 10).
- Postulates in the kernel.
