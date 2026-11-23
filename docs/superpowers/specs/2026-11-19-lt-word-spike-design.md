---
status: done
---

# lt as a word: the defined-operator spike for goal 2

## Intent

Goal 2 (`ROADMAP.md`, "Goals") rests on the premise that a fixed vocabulary saturates, and says that premise is
unmeasured. This spike asks a cheaper question underneath it: does one hand-added extension of the vocabulary pay on
its own laws? The extension is `lt` below the root, as a word: comparisons under `and`/`or`/`xor`, and anywhere else a
word can go. A yes makes the defined-operator table (`PARKED.md`, "Defined operators inside Term" (a)) worth building;
a no is recorded as a negative result, within the limits under "What a no means", and the table stays parked.

It is a vocabulary ceiling probe with mined rules (the free `shr1` rules, `docs/tier-cycle/`, "Even free `shr1` rules
cut M by only 6%", were an oracle ceiling): the vocabulary is added by hand, not grown, so the result can't show "grows
its own vocabulary" and doesn't test saturation.

## Goals, non-goals, anti-goals

- Goal: lt laws served to the loops and a held-out frontier of them (stage 0, no kernel change), then root-only `lt`
  (A) against `lt` as a word on the same laws (stage 1): the verdict is on B against P (mining with the word, the
  interpreter change held fixed), with A to P reported as the interpreter's own effect; a falsifier that can fail and a
  stated effect size.
- Non-goals: changing the class table or its key (every held header and the table pins move with it); proving whole
  laws with a nested `lt` (held-out M doesn't need it); triple or 4-operator lt stream sets (a triples run follows a no);
  the defined-operator table itself.
- Anti-goal: any edit to main's code before stage 1 is approved to keep.

## Approaches and decisions

- **j1 (2026-11-19): `lt` is a zero-extended word.** `lt(x,y)` is an n-bit word whose value is 0 or 1, everywhere it
  occurs. The non-test evaluators already compute this (`ValueMemo` in `rewrite/values.rs`, over the `lt` row of
  `OP_INFO` in `rewrite/term.rs`), so a law file's truth needs no new evaluator. A one-bit "not" is
  `xor(lt(..), sub(0,-1))`; `sub(0, lt(..))` is the n-bit mask of a comparison. Rejected: the 2026-10-09 width-switching Terms proposal
  (`docs/superpowers/specs/2026-10-09-boolean-comparisons-spec.md`), which keeps two sorts and gives `-1` a meaning that
  depends on position; its spike patch does not port.
- **k1 (2026-11-19): interpreter first.** Stage 0 is everything that needs no kernel change; its gate run is the
  cheapest check that lt laws reach the loops, and it supplies A's rules. Rejected: unify first (the largest edit before knowing there is anything to mine); two forms of
  `lt`, root `lt_u` and nested `lt_word` (contradicts j1).
- **r1, s1 (2026-11-20): no one-bit case.** A root-`lt` machine law is lifted to n positions in `machine.rs#tree_proof`
  (the one output bit padded with zero bits), so it keeps its machine proof over any number of variables under
  `lt_word`; `every_input_law` drops `m`. This replaces the one-bit swap this spec first chose (stage 1 plan,
  `docs/superpowers/plans/2026-11-20-lt-word-stage-1.md`).

## Stage 0: lt laws in, measured at root-only lt (arm A)

Searched: tried the odd/even transfer split (removed: held laws reach the loops only through the served-law drop and
the extras' twin filter); tried triples and 4-operator sets (removed: a pair `{LT, op}` grows `lt` under `op` and across
roots, enough to ask the question; triples come after a no); tried restricting where a grown `lt` may sit (removed:
under j1 an `lt` is a word); tried a hand-run measurement at HEAD (removed: the gate scores every band); tried counting
the laws the table closes (removed: 0 by construction, `stream_laws` keeps only laws the table leaves open); tried a new
salt constant beside `HELD_SALT` (removed: the set list joins the memo key, item 3, so `HELD_SALT` serves both
generators); tried classing each
law and splitting M by class through per-law outcome lines (removed: the files hold only the laws the class test keeps,
so the existing per-band M is M on them); tried a share threshold on the unfiltered laws (removed: item 6's band rule
already asks for 1000 kept laws per band); tried a second file of unfiltered laws for the effect size (removed: the bar
is read on the kept laws, see "The A/B", so one lt file kind serves every cell); tried up to four lt bands (removed: the
verdict reads sums, and one band of 1000 is enough); tried a supply threshold on lt stragglers as a stage-0 gate
(removed: A's filter can't see what B's will read; B's count reads a no instead, see "What a no means"); tried keying the class test's congruence on normal
forms (removed: operands compared up to commutation need no rewriter, see item 5); tried passing the lt band through the
control wave as one more band (removed: every control sum and `arm_row.sh` would need an exclusion; separate files
leave them untouched); tried a noise floor N beside the 8% bar (removed: the 140 figure is unmeasured on `held_lt` and
the bar, about 720 on a band near 9000, is far above it; the per-salt sign is the noise read).

Everything lives in a spike branch in a worktree (`.worktrees/lt-word`), never on main; findings go to main as prose.

1. **Stream sets.** `lt_stream_sets()` in `crates/church-bv/src/streams.rs`: the 7 pairs `{LT, op}`; `stream_sets()`
   and its test are unchanged. A stream over `{LT, op}` also yields lt-free laws (its seeds include the table's
   lt-free representatives); those are served like any other law.
2. **Grouping key, in both arms.** `pool_conjectures` (`crates/church-bv/src/machine.rs`) keys on `(class, root is
   LT)`. Under j1 a root `lt` and an and-rooted term of the same values are the same word, so the flag goes, with its
   comment. It is in stage 0, not B, because it decides which laws exist, and both arms must see the same laws. The
   existing streams contain no `LT`, so their laws don't move; the two tests whose pools include `LT`
   (`laws_survive_a_law_file` in `search.rs`, `pool_conjecture_heads_are_the_least_whatever_the_pool_order` in
   `machine.rs`) pin nothing.
3. **Served sequence.** `build_streams` takes a set list, and the set list joins `stream_sequences`' memo key
   `(salt, levels)` (two generators in one test process must not share an entry); the loops and extras use the 56 sets then the 7, one 63-stream
   round-robin. The two ignored pins `stream_sequences_are_pinned` and `stream_sequences_are_pinned_at_salt_0` are
   re-pinned in the spike, and the two non-ignored tests that call `build_streams` directly pass the 56 sets. The
   `stream_sequence`/`stream_sequences` wrappers default to the 63 sets, so the extras move too. `regenerate_held` is
   not rerun: the control files stay main's (a rerun would move them).
4. **Held laws.** A new module `crates/church-bv/src/held_lt.rs` (`classes.rs` is near the size limit). Its path
   function and reader are non-test (`scope_extras` reads the file); the generator is an ignored test, as
   `regenerate_held` is; the header comes from a `pub(crate)` header function in `classes.rs` taking a label (today's
   `held_header` is private). It runs its own 7-stream round-robin at `HELD_SALT`, then `HELD_SALT + 1` and on (at most 8 salts, o1 2026-11-20) until one
   size has 1000 (c) laws, the keep-one-per-key set spanning the salts, each built at `held_levels(17)` (the
   control bands' top), so every size up to 17 is reached (each level is a budgeted sample, so the histogram, not the growth count,
   decides the band), with the existing filters (`width8`, normal forms differ, all 3 variables) plus `is_law`
   (widths 1 to 6, as `check_laws` screens, so every file law is scored) and the class test below. Drop the laws that
   are twins (`twin_key`, as the extras' filter uses) of the first 300 laws of phases 1-3 of each of salts 1, 2 and 3's
   63-stream sequence (a loop over the salts that `regenerate_held` does, with exact pairs, for salt 1 only; the lt law
   space is small), and keep one law per `twin_key` within the file (a law with no key is dropped, as the extras' filter drops it).
   Variants the key keeps apart (`and(lt(x,y),-1)` beside `lt(x,y)`) can still form a family one rule closes.
5. **The class test.** A law is kept only if it needs a fact about `lt`: it has an `lt` below a root on some side, and
   it stops holding when each `lt` subterm, innermost first, is replaced by a fresh free variable (congruent ones share
   one when their operands are equal after the inner replacements, with the operands of `add`, `and`, `or` and `xor`
   sorted), checked exhaustively at width 4 (`ValueMemo::exhaustive` and `agree`, 2^20 inputs at 5 variables, one memo
   per law). The replacement drops both what `lt` compares and its 0/1 range, so a law that holds without them (by
   Boolean algebra, arithmetic or congruence) is not kept. A law whose replacement needs more than 5 variables is
   dropped, and the generator prints that count per size. A congruence the key misses gives an extra variable, which
   can keep a law a finer key would drop, or push it over the cap. The test runs once, at generation; every cell reads
   the same file. Call the kept laws (c).
6. **The band and its file.** Print the size histogram of (c), then take one band: the smallest size (a law's larger side, as the control bands
   measure it) with at least 1000 (c) laws, its first 1000 in sequence order, exact size. The smallest size is the one the size-5 pool reaches
   best, so a yes is a ceiling for larger laws and a no does not cover them. A term with an `lt`
   below its root gets no table step (either no representative, or one whose verdict fails: the verdict needs
   `add_free` or the machine, and both refuse it; only the second prints `CLASS_UNUSABLE`, so the print is no count),
   so sizes follow counts, not table reach. `crates/church-bv/data/held_lt.txt` holds the band, with the existing
   header plus the word `lt` (`held lt laws of size ..`, so a control reader refuses it); the digit-only patterns
   (`held_files_are_the_bands`, `bands()` in `streams_ab.sh`) skip it.
7. **The gate.** `scope_extras`' twin filter (`crates/church-bv/src/driver.rs`) adds the `held_lt.txt` laws.
   `bands()` and `held()` in `scripts/gate/streams_ab.sh` take the file pattern as an argument (the control call keeps
   the digit-only match); `arm()` calls `held()` for the control bands, then as a later wave for `held_lt.txt`, with
   its own temp dir. The existing derivation (`${hf##*held_}`, less `.txt`) gives the band token `lt`; the lt call
   writes its rows to `held_lt_bands.txt` and its own total file, so `held.txt`, `held_bands.txt`, the salt and total
   lines, the `bands` awk and `arm_row.sh` see only the control bands; `arm()`'s `rm -f` clears the two lt files too. A held-only mode runs one exe on
   another arm's saved per-loop `rules.txt` (cell P): it scores the control bands and `held_lt.txt`, with no sweep and
   no table-only rows, and clears and writes `s<salt>_P/`. The `ARM_CACHE` hash input adds
   `held_lt.txt` beside `bands()`'s files, and `test_gate.sh`'s `hfiles` mirrors it, with a case that a changed lt file
   changes the key and one that the control total is unchanged with the lt file present. All of this lands in stage 0,
   before A runs, so A's cached run supplies P's rules. Control-band M in this branch is compared only within it (the 63-stream sequence moves the served
   windows). A panic in the first `table()` step, or in `Prover::holds` on a proposed rule with an `lt` below its root,
   is a finding to fix in the spike, not a reason to stop.

Arm A is this branch; its gate run (salts 1-3: the stage-0 exe, frozen by copy outside `target` with its `.exe.env` beside it,
in both slots, so the second arm is a cache hit of the first) gives A's M on `held_lt` and the rules P runs on.
`streams_ab.sh`, `arm_env.sh` and `runs.exe` stay as they were between the two runs (they are in the cache key).
Stage 1's gate run puts the same copy in the A slot, so A is a cache hit and P reads
the rules saved in that A directory; item 5 lands after the verdict, outside the copies the A/B uses.

**Count-only credit.** All cells are scored count-only (`CHECK_FAST=1`, `scripts/gate/arm_env.sh`). Every closure a
cell counts is true under j1 (atom collapse holds for any word atom; an `lt`-rooted rule fired below a root holds
because zero-extension preserves equality), but not every one builds: at HEAD an `lt` is typed `bv 1`
(`Compiler::ty`, `rewrite/plan.rs`) under operators whose operands are `bv n`, and B's rules over a nested `lt` have no
proof path until stage 1 item 5. So M (the laws left open) understates what a cell really leaves open, and the A/B
leans toward a yes; a yes therefore triggers the defined-operator table only if item 5's sample passes. Otherwise the
yes is recorded as count-only credit and the table stays parked.

**Stage 0 passes** if `held_lt.txt` exists (a size with 1000 (c) laws). Otherwise the sequence must weight the lt
streams before the question can be asked.

**Stage 0 supply (measured 2026-11-20).** One held salt fell short: run `2026-11-20-ltw-t5-held`, 120649 sequence laws,
kept per size 7:28, 9:269, 11:545, 13:563, 15:384, 17:148, so the generator draws more salts (item 4). Three salts
pass: run `2026-11-20-ltw-t5-held-b` (salts 7777777-7777779, about 121k laws each, 14.0 GB peak commit, the memo keeps
every sequence) kept 7:32, 9:459, 11:1229, 13:1336, 15:1052, 17:405, so the band is size 11. The 2-fresh-variable cap
drops most (199984 laws over it, against 4513 kept); the other drops were 52001 not `is_law`, 52607 no twin key, 27581
served twins, 13416 duplicate keys, 3904 no `lt` below a root and 9395 that hold without an `lt` fact. The supply per
salt is nearly additive (545 kept at size 11 from one salt, 1229 from three), so salts overlap little. The 7 `lt`
streams also grow the served sequence: about 3.9k laws each against about 1k per control stream, +47% at 2 growths
(58125 to 85220 laws at salt 1), which moves the loops' phase windows (stage 1 sizing).

## Stage 1: lt as a word (arm B, after stage 0 passes)

Searched: tried a whole-term every-input fallback in `prove_eq` (removed: held-out M = proved - free + none counts a
machine-proved law and an unproved one the same; `docs/tier-cycle/`, "Metrics"); tried a new kernel primitive (removed:
a closed Church lambda in `ops_for` is conservative); tried dropping the one-bit case (kept at first: the machine proves its
rules over any number of variables, every input stops at 3; then dropped by r1, s1, since the lift keeps those proofs); tried folding `index_lt` alone, and leaving the miner's
subterm filter (removed: the pool builds no term with an `lt` inside, and the filter takes no add- and sub-free and-rooted left side with
an `lt` below, so B's pool route would mine almost nothing A's can't; A's cross-side route can already propose rules
with an `lt` below, though A has no proof path for them); tried building the proofs on the verdict path (removed: the
verdict is count-only, so the compile-site lift, `witnessed` and the sample come after it).

All in the spike branch, on top of arm A. Items 1-4 are the verdict build; item 5 comes after the verdict.

1. **The operator.** `lt_word(n)` in `ops_for(n)` (`crates/church-bv/src/rewrite/term.rs`): a closed Church lambda, the
   zero-extension of `lt_u(n)` (defined in `crates/tatic-wasm/src/encoding/gates.rs`). Nothing goes into `Postulates`.
2. **One sort.** Every term types as `bv n` (r1, s1). The sites (grep of `LT` and `ops_for` in
   the crate, 2026-11-19): `Compiler::ty` (`rewrite/plan.rs`), `lt_roots` and `law_proof` (`rewrite/laws.rs`),
   `every_input_law` (`rewrite/rules.rs`), `tree_proof` (`machine.rs`, with `values.rs`'s `ops_for` call under it), the
   other `ops_for` callers (`Compiler::new` in `rewrite/plan.rs`, two in `machine.rs`, both on the word table), and `join_usable`'s `is_lt` guard (`rewrite/join.rs`, goes). The rewriter's stopper and atom cases (`rewrite/rewriter.rs`)
   are checked once `lt` can nest.
3. **Root-only rules (r1, s1).** A rule with both sides `lt`-rooted and no `lt` below either root is proved by the
   machine as before, its one-bit result lifted to n positions in `tree_proof`. Every other rule with an `lt` is
   proved by every input over n positions under `lt_word`; the miner proves at n = 4 with `EVERY_INPUT_BITS` = 12, so
   such a rule needs at most 3 variables (the cross-side route makes 4-variable ones; they fail and are counted).
   `Machine::parse` still refuses an `lt` below a root (it is bit-serial and can't see bit n-1 at bit 0).
4. **The miner.** `Pool::new` (`miner/candidates.rs`) builds its size-5 terms over `LT` as well as operators 0-4, and
   `index_lt`'s `lt` roots (operands up to size 3) merge into the main index without duplicates; `Pool::equal` loses its
   `LT` branch. The straggler filter becomes `t.contains_op(LT) || t.uses_add() && t.size() >= 3`, with
   `contains_op` a new recursive `Term` method beside `uses_add`, so an and-rooted subterm with an `lt` below is a left
   side; the cross-side route stays as is (it needs `add` or `sub`, `uses_add`).
5. **Buildability, after the verdict.** The lift for root-`lt` machine laws is already in `tree_proof` (r1, s1); `witnessed`
   (`rewrite/plan.rs`) gets a `good_lt_word(n)` arm in place of its `xor` default for `LT` (`PARKED.md`, the `witnessed`
   entry); unit tests (a three-variable rule with an `lt` below its root proves at n = 4; a mixed-root rule proves over
   n positions); and a sample of the closures behind the cut: for the third loop of each salt, walk
   `held_lt.txt` at a stride of 7 (wrapping), one law per process, count-only, until 10 laws are free under B's rules
   (the `CHECKED` line's free count is 1; machine-proved laws are skipped, since the machine refuses a nested `lt`)
   and not free under P's rules for that loop, or the file is used up; check each of the 30 again under B's rules
   without `CHECK_FAST`. The sample passes if at least 90% of them build and check, with at least 30 found (free
   choices, fixed before the run). The count of B's free laws that P also frees is printed beside it.

### The A/B

- Two cells, salts 1-3 with 3 loops each (9 in all), by `scripts/gate/streams_ab.sh`: B (B's exe and rules) and P
  (B's exe with A's rules, the held-only mode). B against P is the effect of mining under B (the pool's `lt`
  vocabulary and the one-sort prover the mine runs on), which is what the defined-operator table would give.
- **The cut.** The relative cut of a band set is (P's M minus B's) over P's M, over the loops in question. B's rules
  also differ from P's on lt-free structure (a larger pool under the same budget), so the `held_lt` cut is compared
  with the control bands' cut rather than read alone.
- **Falsifier.** Reject "lt as a word pays" unless B's relative cut on `held_lt` is positive in each of the 3 salts and,
  over the 9 loops, larger than its relative cut on the control bands. The 3 signs are three rule-set draws on one
  fixed law set, a noise read, not evidence of generality over laws.
- **Effect size.** A pass is a yes only if B's 9-loop relative cut on `held_lt` is at least 8%. The free-`shr1` oracle cut a
  whole, unselected held-out M by 8.2% and the repo read that as small (`docs/tier-cycle/`, "Even free `shr1` rules cut
  M by only 6%", whose 6% is loop M); (c) is selected for needing `lt`, so the two figures are not comparable, and 8% is
  a floor borrowed from it, not a match. A pass under 8% is "real but small" and doesn't trigger the defined-operator
  table.
- Reported beside it: `held_lt` M for A, P and B (9-loop sums; A to P is the interpreter's effect, context, not a
  trigger), A to P on the control bands (must be 0: lt-free laws, the same rules; else the one-sort change disturbed
  lt-free scoring and the run is a finding), P's control M and both relative cuts per salt (signed), the lt straggler
  counts, and B's chosen rules with an `lt` below a root (from the `RULEMINER chosen` lines). A loop's lt straggler count
  is the number of distinct normalized pairs with an `lt` below a root in its mines' loud `RULEMINER straggler` lines
  (`miner/laws.rs`): laws the screen or carry cap skip print nothing, and with the default `POOL=1` (the gate sets none)
  each printed law is one a mine reads. Its reader is written in stage 1 and reads A's persisted run and B's; nothing in
  stage 0 reads it.

### What a no means

The class table keeps its `lt` sort flag (`classes.rs`) and gives a term with an `lt` below its root no usable step in
every cell. Pool terms with a nested `lt` stop at size 5 (`lt` roots at 7, operands up to 3); the streams are pairs; the cross-side route needs `add` or `sub`; some (c) laws
need an order fact (transitivity across several `lt`s) that no rule of at most 3 variables states; the class test
drops laws whose replacement needs more than 5 variables; and a loop where B's mines read fewer than 20 lt stragglers
(B's count; a free choice, fixed before the run) gave B little to mine, so a no that rests on a salt with such a
loop is read as unanswered. So a no says "rules over
lt as a word, from pairs and a size-5 pool, don't pay without the table", not "the vocabulary can't pay"; a triples run
comes before closing the question.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| `lt_stream_sets`, `build_streams` set list | `streams.rs` | the 56-stream sequence (spike only) | nothing |
| held_lt generator, class test, constants | new `held_lt.rs`, `data/` | nothing | nothing |
| grouping key without the `lt` flag | `machine.rs#pool_conjectures` | `(class, root is LT)` | the flag and its comment |
| `bands()` and `held()` by pattern, `held_lt_bands.txt`, the lt file in the cache key, held-only mode (P), extras twin filter | `streams_ab.sh`, `test_gate.sh`, `driver.rs` | digit-only bands, sweep-only arms | nothing |
| `lt_word(n)`, `good_lt_word(n)` | `rewrite/term.rs#ops_for`, `rewrite/plan.rs` | `lt_u` as `LT`'s only meaning | the `xor` default for `LT` in `witnessed` |
| one sort, the lift in `tree_proof` (r1, s1) | `plan.rs`, `laws.rs`, `rules.rs`, `machine.rs`, `values.rs`, `join.rs` | root-only `lt` cases | the `is_lt` guard, `m`, `Compiler::ty`, `k_var_law_to`'s `ty` |
| one pool over `LT`, the straggler filter | `miner/candidates.rs` | `index_lt` | `index_lt`, `Pool::equal`'s branch |

`lt_u` stays (`lt_word` zero-extends it, and `tree_proof` runs on it). The class table's `lt` flag stays: changing it moves the key, every held header
and `the_full_table_is_pinned`. Leftovers go to `PARKED.md` when the spike closes: the table's `lt` sort and table steps
over a nested `lt` (trigger: a yes, or a key regeneration); the defined-operator table's trigger becomes this verdict.

## Left to the builder

- The zero-extension lambda, and (item 5) the compile-site lift's exact place in `Compiler::proof`; the `LT`-slot swap
  is gone (r1, s1).
