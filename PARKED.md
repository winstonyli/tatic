# Parked work

The one list of deferred, parked and unbuilt work (format: `~/.claude/VERSIONING.md`, "Roadmap and parked work"). Each
entry: what, why parked, trigger to reopen, evidence (with the date it was verified), status. The findings themselves
stay in `docs/tier-cycle/README.md`; this file points into it. Add an item the moment it is parked; delete it when it is built
or fixed, and say so in the doc. Milestones are in `ROADMAP.md`.

Status words: `parked` (deferred; the note says whether it was ever built or tried), `held for <check>` (waits on a named
run or decision), `decided against` (measured and rejected; kept short so it is not retried). A finding is cited by section or paragraph title, never by line (its lines drift); code by file and symbol.
"Entry below" or "entry above" names another entry of this file.

## Proposer and loop

- **Proposer targets beyond ranking: laws beyond 5 nodes, and new definitions** — why: the floor turned out not to be about size; (c) waits on a way to check conservative definitions. Trigger: (a) when larger laws are shown to teach rules the loops miss: met 2026-10-26, mining fresh laws of the held-out sizes (bands 13-17; the loops serve up to 13) cuts held-out M by up to 28% ("Fresh laws of the held-out sizes do as well"); (c) when conservative definitions can be checked and add expressiveness (the enumerator vocabulary did not pay: "Definitions as an enumerator vocabulary", entry below). Evidence: `docs/tier-cycle/` ("The proposer model's target: ranking"). Status: (a) done in v0.5, which feeds those laws to the mines as large extras rather than serving them (`git tag -n99 v0.5.0`; the two other routes are the entries below); (c) its enumerator form decided against 2026-10-26 (entry below), the rest parked.
- **Mine large laws after the loop (v0.5)** — what: after a loop's last batch, mine fresh laws of the held-out sizes in
  chained batches of 250, as the probe did (-27.7% held-out M at 1000 per band). Why: a second way of feeding the miner
  laws the loop does not serve, beside the extras, which already do that inside each mine; mixed into the mines they
  gain what the dose predicts ("As the loop's extras"). Trigger: the extras fall short of the probe's gain at the same
  count. Evidence: `docs/tier-cycle/`, "Fresh laws of the held-out sizes do as well" and "As the loop's extras".
  Status: decided against (2026-10-26).
- **Serve laws of the held-out sizes (v0.5)** — what: grow the loops' own sequence 4 times (`STREAM_LEVELS`) so the
  batches hold laws up to size 17. Why: bands 15 and 17 would no longer lie past the loops' sizes, so the frontier
  (the frontier of `v0.5.0`, `git tag -n99 v0.5.0`) would change meaning; loop M would stop comparing with history, and serving large terms costs.
  Trigger: a frontier defined some other way. Evidence: `crates/church-bv/src/streams.rs` (`STREAM_LEVELS`),
  `crates/church-bv/src/classes.rs` (`HELD_BANDS`). Status: decided against (2026-10-26).
- **A library of mined definitions that outlives the loop** — what: definitions one loop mines are kept and seed later
  loops (DreamCoder-style), instead of each loop mining its own and dropping them at its end. Why parked: by decision
  (2026-10-25, v0.4 design): definitions, one of v0.4's levers, were to be tested per loop
  on the gate's A/B as it stands; a library needs a stored format, a keep-and-forget policy and an order across
  loops, and makes the gate's A/A path-dependent. Trigger: per-loop definitions shown to pay (the enumerator
  vocabulary does not: entry below), and a consumer that needs vocabulary to compound across loops (v0.6 was to be
  that consumer but closed as a selection milestone, and the cycle is goal 3, which is held). Evidence:
  `docs/tier-cycle/`, "They do not transfer"; `ROADMAP.md` (goal 3) and `git tag -n99 v0.6.0`. Status: parked.
- **Defined operators inside `Term`, and normal forms that fold them** — what: (a) a defined operator as a real `Term`
  operator (index 8 and up in a run-time operator table), unfolded at the prover boundary, so rules print and weigh in
  the defined vocabulary; (b) on top of (a), the rewriter folding a definition's body back into its operator, so normal
  forms carry it. Why parked: by decision (2026-10-25, v0.4 design): v0.4 was to build definitions as a vocabulary of the
  enumerators, expanded to base operators as terms are built, since an abbreviation changes no match and reach is
  counted only where enumerators count size (that lever was then decided against: entry
  below). (a) touches six subsystems: the shape and `PatIndex` bit layout
  (`1 << o`, `CLASSES`), `rewrite_uncached`'s per-operator branches (an operator with no truth table that it does not name is left as it is),
  the machine prover (`Machine::step` compiles a row with no truth table, other than `ADD` and `SHL1`, as a subtractor, `machine.rs`),
  `witnessed` and the class table's key header; a missed site misproves silently. (b) adds a fold rule
  per definition and a confluence argument, and pays only for expressiveness, which abbreviations do not add. Trigger:
  (a) when a consumer needs the named form (the GPU model reading rules, or a rule order that should weigh a defined
  operator as 1); (b) when a definition must appear in normal forms. The lt-word spike's yes was a trigger until
  2026-11-21: its item 5 passed (30 of 30 built: `docs/tier-cycle/`, "`lt` as a word pays on its own laws, counted only
  (the lt-word spike, 2026-11-20)", "Item 5"), but it measured `lt` added by hand as a base operator, which cannot be a
  definition (a root-only borrow stream in the machine, a second sort in the class table), and the only definitions a
  table could hold today are abbreviations, decided against in the entry below; so it no longer counts. Evidence:
  operator-site survey, 2026-10-25 (`crates/church-bv/src/rewrite/term.rs` shape bits and `rewrite/rewriter.rs`
  `rewrite_uncached`, `machine.rs` `Machine::step`), re-surveyed 2026-11-21 (about 14 per-operator sites). Status: (a)
  parked, by decision 2026-11-21 (no consumer, no member); (b) parked.
- **Definitions as an enumerator vocabulary (v0.4's definitions lever)** — what: definitions the miner's enumerators
  build terms from, expanded to base operators, so a candidate reaches larger terms within the same size caps. Why
  decided against (2026-10-26): an abbreviation adds only reach past the size caps, and that reach does not transfer.
  Mining half of each held-out band at the cross-side cap of 17 nodes instead of 13 cuts the mined half's M 652 to 219
  but the other half's only 1614 to 1610 (of 1951); the transfer is the multi-law rules cap 13 already finds.
  Definitions that add expressiveness (new operators in normal forms, comparisons under `and`/`or`) were not tested
  and stay with their own entries. Trigger: none for abbreviations (a definition that adds expressiveness reopens the
  entries above). Evidence: `docs/tier-cycle/`, "They do not transfer". Status: decided against.
- **Search alongside execution, and laws uniform in the width (goal D)** — what: proof search running concurrently with execution, and laws proved for every width `n`. Status: decided against; the width-uniform stack (`uniform/`, `wfold.rs`, `wnat.rs`) had no consumer, deleted 2026-11-14 in aed1363, restore with `git revert aed1363` or `git show aed1363^:<path>` (e.g. `git show aed1363^:crates/church-bv/src/wnat.rs`). Findings stay in `docs/tier-cycle/`, "The level wall is Church's". Width evidence without the stack: `docs/tier-cycle/`, "The held-out laws under an SMT solver (2026-11-19)".
- **Delete the hand-written law families for the width-free fold** — what: drop the Church-indexed families once `wfold.rs` could prove stream laws at every width. Status: decided against; both sides were deleted 2026-11-14 in aed1363, restore with `git revert aed1363` or `git show aed1363^:<path>`.
- **A width-free decider for the loop's eight operators** — what: extend `Machine` with guess cells for `shr1`, deciding offline whether a rule holds at every width. Why parked: it moves no decision: M does not move (`2026-10-25-shr1-oracle` moved it only 1718 to 1620), `every_input_law` (`prove_rule`'s fallback, rules of at most `EVERY_INPUT_BITS` input bits) may close the same laws at width 4 for about 0.4 s per `shr1` winner (an estimate, doc 11), and it is a meta-level check, not a kernel proof. A survey probe found no failure among the 1325 distinct final rules of 30 B-arm loops of `2026-10-26-everyinput-ab` at widths 1-30 on 150 inputs per width, controls caught: testing, not proof, not rerun, and not recorded as a run. Trigger: a served width above 4, or goal 3 wants a width-free truth signal. The untrusted BDD oracle for the miner is the same idea held behind the same trigger (`docs/decisions/2026-11-30-a-more-novel-kernel.md`, "A conversion cut in the case tree (k1, 2026-11-30)"). Evidence: this entry alone: the probe's output was not kept, so the 1325 figure cannot be checked; `2026-10-25-shr1-oracle` is a row in `docs/runs.md`. Status: parked.
- **Port the loop to rings (table refactor, instance builder, metric E)** — why: estimated at 2-3 days; the spike (8a1df7d, not merged) is kept as `docs/runs/2026-10-17/patches/ring_spikes.patch`. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Ring-theory spikes"). Status: parked.
- **Percentile difficulty band for the proposer** — why: only the fixed band was built. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Related work"). Status: parked (not built).
- **FunSearch-style collapse control (signature-clustered sampling with a length preference) and AlphaGeometry-style traceback targets** — why: listed as ideas 3 and 4 of "Ideas to take"; not built. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Related work"). Status: parked (not built).
- **The promoted rules' precedence (tried before run-time rules)** — why: not tested by the promotion-iteration sweep (its other open arm, pooled loops on mix3, went with the families on 2026-10-23). Trigger: none stated. Evidence: `docs/tier-cycle/` ("Promotion as an iterated sweep"). Status: parked (not tested).
- **Other ways to build the past-domain held-out set** — what: (a) generate the ablation held-out set at run time from a held-out salt of decision 8's streams instead of frozen files; (b) stratify it per stream (a fixed count from each of the 56) instead of per size band. Why parked: by decision (spec `docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md`, decision 10): (a) would move with any generator change, so ablations at different commits stop being comparable; (b) bitwise-only streams find almost no open laws, so their quota would come from very few. Trigger: (a) when regenerating the files becomes a burden (the key or table size changes often); (b) when the per-band set turns out to miss an operator set an ablation depends on. Evidence: `docs/tier-cycle/`, "Rotating over every operator pair beats the best pair" (per-pair yields, 2026-10-23). Status: parked.
- **Drop the served laws' twins from the held-out set, not only exact copies** — what: `regenerate_held` drops a law
  salt 1's loops serve only when it is the same pair of terms; a twin (the same law up to renaming or a class-equivalent
  subterm, `canonical`) stays, and a rule mined on it would flatter held-out M. Why parked: changing the filter moves the frozen files
  every ablation compares against, and both arms of an A/B see the same twins. Twins are not few, though: 27% of the
  laws salts 1-10 serve are twins of a held-out law, in every band (2026-10-26, "What the loops see of the held-out
  laws"), so the absolute held-out M and frontier are flattered. Trigger: a held-out M gain an ablation rests on that the
  twins could explain, a claim about the frontier's absolute level, or the next regeneration for another reason
  (dropping twins of the laws the gate's salts 1-10 serve; the extras need no such step, since `scope_extras` drops
  held-out laws and their twins as it draws them, 66a9810). Evidence: `crates/church-bv/src/classes/tests.rs`
  (`regenerate_held`), run `2026-10-24-held-15-17-2` (`HELD` lines), run `2026-10-26-held-overlap`; phase 2 final
  review M3 (2026-10-23). Status: parked.
- **The extras: count, draw, source and slicing** — what: each loop's mines get extra laws beside the loop's own
  (`scope_extras`, `crates/church-bv/src/driver/extras.rs`, since 66a9810 on 2026-10-28): from the stream sequence grown as deep as
  the held-out bands (4 growths, every phase and size), the first laws the filter keeps against the served laws and the
  held-out laws and their twins, each mine its own n = `EXTRAS_N` (319) in fresh slices, drawn at the salt (`GEN_DRAW`
  moves the draw). Before it: the first 1650 laws of phase 0 of the 2-growth sequence, n = ⌊0.16 L⌋ in shared slices.
  One entry per knob:
  (a) *Count n.* Held-out M falls about 770 per e-fold of n with no knee up to 9900 extras (farther arms bend it
  to a floor: "A floor, at four times the extras"), and walk grows about linearly in n, so n is
  a price, not an optimum ("Count and slicing", runs `2026-10-27-xgrid-*`); 319 bought most of the gain at a fraction
  of 9900's CPU (the landing gate: "Count and slicing", run `2026-10-28-land-n319`). The share f (`GEN_F`) went with
  it: n is set directly. Cheaper ways to the same held-out M (2026-10-28, "Cutting a mine short" and "A join budget
  for the mines alone"): a stop rule loses to a smaller n by 460-750 (run `2026-10-28-ladder-f9900h2c`; decided
  against); a lower join budget in the mines alone keeps held-out M down to 100 (5166 against 5340 at 21% of the job
  CPU), and at n 688 gives 4622 at budget 100 and 4577 at 250 against 4690 at 1000 (1247, 1671 and 8870 s of job CPU;
  100's salt 3 ran under heavy load; on every salt its op count is 45-46% of 250's and its walk 26-28%); budget 0 is
  no better than 100, probably worse (5271 against 5166, at the noise; worse on loop M and band 11)
  (runs `2026-10-28-mjv-*`; landed 2026-10-30 as the mines' default at n 319), so it makes larger n cheaper. Trigger: a question resting on the extras' best held-out M, or
  mining made cheaper (met: budget 100 landed). Status: decided (n1, 2026-11-22): n 319 at budget 100 stays the mines' default, as landed 2026-10-30; n 688 at 100 is
  not taken (held-out M 4622 against 5166, at 1247 against 627 s of job CPU on salts 1-3). The trigger above reopens it.
  (b) *Draw: a learned ranker choosing which laws each mine takes.* Redrawn lists leave batch 0 and job CPU unchanged,
  and the best of four draws saves 51 of about 2230 M, against 7-37 points of held-out free share for having a library
  at all ("How much choosing the extras can gain", "Does the choice of extras move the frontier?", runs
  `2026-10-22-gen-draw1` to `3`, `-draw-band`). Trigger: a much smaller n, or a vocabulary that makes some laws far
  more useful than others. Status: decided against.
  (c) *Source.* Padding laws lost to the stream (M 40 against 29, worse on 6 salts of 10); the mixed grammar had M 21
  against the non-padding laws' 10 at 9 against 26 times the stream's loop time and was held for a cost limit (runs
  `2026-10-17-gen-wide`, `-gen-round-a`, `docs/runs/2026-10-17/README.md`). No source switch is left in the code: the
  deep stream sequence is the only source (66a9810). Status: decided against (a new source would be a new arm).
  (d) *Shared slices* (a loop's mines mining the same n laws): they beat fresh slices on the families (round A,
  2026-10-18), but on the streams with the deep source distinct laws per loop matter more than laws per mine: fresh
  got 90% of shared's held-out gain at half its CPU at 4950 and 93% at 41% at 9900 ("Count and slicing", runs
  `2026-10-27-xgrid-f4950h`, `-f4950`, `-f9900h2`). Deleted in 66a9810 (`xgrid.patch` in
  `2026-10-27-xgrid-exes` has both). Status: decided against.

- **Learned proposer, stage 2 (the cycle) and richer scorers (v0.6)** — what: refit the scorer each round on the labels of
  earlier rounds; or a richer model (more features, a Rust ML crate, the GPU model) behind
  an offline scorer. The stage 1 scorer, `SCORER`, `select_extras` and `RULEMINER_TRANSFER` were removed on 2026-10-31 (recover with `git show 8d9ceaf^:tests/church_bv/scorer.rs`). Why: stage 1's count-feature scorer found offline signal (test AUC 0.691 vs size-only
  0.528) but no curve shift: held-out M worse than random at n 80/160/319 and 1.1-1.4x the CPU. Trigger: a model that sees a law in context (the other laws of the mine) or a different kind of feature, beating random beyond the redraw spread (sigma 76 held-out M over salts 1-3). Context model, offline only (2026-11-01, `docs/tier-cycle/`, "A context model over the extras"): at k in {40, 80} it ranks credited laws above the per-law model and `small` (both intervals above 0, 7 of 7 salts; the first bar {80, 160} had no room at 160 and was amended by the user), so the offline trigger is met; the stage-2 gate (Q2, `docs/superpowers/plans/2026-11-01-ctx-scorer-q2.md`) ran 2026-11-04 and is null: `ctx` selection vs `small` at pool 4 is D +99 / -50 at n 160 / 80 on salts 1-3 (T 76 / 163) and +12 / +66 on salts 4-6, so no effect of at least T held-out M was detected (not "no context signal"; runs `2026-11-04-q2-p-c160`, `-c80`, `q2-r-c160`, `q2-r-c80`, `docs/tier-cycle/`, "Q2 primary run"). The context scorer (`Keep::Ctx`, `RULEMINER_CTX_WEIGHTS`, `ctx_scorer.rs`, the pool dump, `scripts/study/q2_arms.sh`) was deleted 2026-11-14 in aed1363, restore with `git revert aed1363` or `git show aed1363^:<path>`; the fitted weights stay in `docs/runs/2026-11-01/ctx-weights/`. Untested follow-up: repeat the stage-0 dump at `EXTRAS_N` 80 and 160 and refit on those labels (the fit/serve shift). Evidence: `docs/tier-cycle/`, "A learned scorer
  over the extras" (runs `2026-10-31-v06-labels`, `v06-g1` to `g6`). The size-blind refit and the w2 transfer label (2026-10-31, runs `v06-g7` to `g12`) were also null: three scorers over count features all lose to random. Status: parked. Straggler-first selection from the mine's own verdicts (the second try, runs `v06h-g1` to `g5`) lowered held-out M at every n but at 1.4-1.9x the CPU, null by the rule; the trigger is a selection or model that beats random at equal CPU (2026-10-31). Selection by the mine's own verdicts did beat equal-work random at n <= 160 (`cheap`, then `small`, 2-4% of about 4800 held-out M, runs `v06k-g1` to `g12` and `v06j3-g1`, `g2`) and is v0.6's answer (`git tag -n99 v0.6.0`); what stays null is a learned model and a selection that wins at equal CPU past n 160.


- **Cheap selection beyond mined-rule steps (v0.6)** — what: a cap or pool larger than about 4n that keeps mine 1 selective past n 160. Why parked: `small` (steps then normal-form size) fixes the dead key and holds held-out M at 4-15% fewer match/op counts (`v06j3-g1`, `g2`), 1.95% fewer instructions at n 160 salt 1 (`v06j3-icount`, `v06j3-icount-sm`); the crossover is charted (wins n 80-160, loses n 200 and 240, `v06h2-g1` to `g6`) and its cause read from the logs; a better key is a new design with no evidence. Trigger: a decision to use selection in the loop at n above 160, or a key that is nonzero under an empty base. Evidence: `docs/tier-cycle/`, "The cheap variant" (runs `v06h2-g1` to `g6`, `v06k-g1` to `g12`, 2026-10-31). Status: parked.
- **Credit-guided / coverage-guided extras (c1, a2) (v0.6)** — what: a cross-loop credit file (a2/c2) and any other per-law signal for the pool. Why parked: three per-law signals have now failed to beat `cheap` or random at matched work (the stage-1 scorer, the binary coverage class which equalled `cheap`, the graded reach which lost by 86-88 or was noise); loops do not chain in the sweep, so a2 would also need a new carry path. Decided against for reach-by-served-candidates in both directions. Trigger: a signal that is not a function of one law and the served candidates (for example the marginal gain of a law to the greedy set), with an offline check on one mine's logs first. Evidence: `docs/tier-cycle/`, "The cheap variant" (runs `v06n-g1` to `g4`, `v06g2-g1` to `g4`, 2026-10-31). Status: parked.
- **Sibling proposer (l3, v0.6)** — what: a proposer that suggests new laws beyond the pool (a model or a second miner), not a selector over a fixed pool. Why parked: v0.6 closed with selection only; every per-law selector signal tried (stage-1 scorer, coverage class, graded reach) failed to beat `small`/`cheap` (`docs/tier-cycle/`, "Graded reach keys"). Trigger: a pool whose best laws a selector cannot reach, shown by held-out M still rising with pool size at fixed n. Evidence: `docs/tier-cycle/` sections "Crossover and steps" and "Graded reach keys", 2026-10-31. Status: parked.
- **Marginal extras selection (h1b, v0.6)** — what: pick pool laws by what they add to the mine (for example stragglers whose candidate left side no kept law has yet, or those still uncovered after a first greedy pass over the served stragglers), instead of the first n stragglers. Why parked: straggler-first (h1a) bought held-out M at 1.4-1.9x the CPU of a random draw of the same n, and doubling n was the cheaper route (r638 4600 at 910 s against h319 4498 at 1252 s); h1b targets the same cost only if it cuts mine work, which is not shown. Trigger: a selection that reaches a random arm's held-out M at lower job CPU (the rule in `docs/superpowers/specs/2026-10-31-context-aware-selector-design.md`), or a way to drop the cost of proving the extra stragglers. Evidence: `docs/tier-cycle/`, "Selecting the extras by straggler verdict" (runs `v06h-smoke`, `v06h-g1` to `g5`, 2026-10-31). Status: parked.

- **Extras selection: test gaps left from the v0.6 review** — what: no test for the driver's `run_loop` env push (`n == pool` and the bad-value panic messages are tested since 2026-10-31). Why parked: the selector is off by default after the null result (`docs/tier-cycle/`, "Selecting the extras by straggler verdict"); the pool-start miscount (now `read_named_laws(..).len()`) and the config-parse test are fixed. Trigger: a rerun of the selector (h1b). Evidence: final review of 2026-10-31. Status: parked.
- **Classify mined-rule failures by Lakatos's counterexample taxonomy** — what: label each rule the miner proposes and the
  gate rejects as a global counterexample (refutes the claim), a local-but-not-global one (refutes a lemma, not the
  claim) or a monster to exclude by sharpening the definition, as in Lakatos, *Proofs and Refutations* (1976), then
  check whether the label predicts which repair (guard, narrower rule, new definition) works. Why parked: a research
  lens suggested by the mentor's reading, 2026-11-04; nothing measured, no known failure that needs it. Trigger: a
  loop's rejected rules cluster by cause and the repair choice is still ad hoc. Evidence: none yet (the lens is
  untested on the loops' rejected rules). Status: parked.

## Rewriter, rule order and the floor

- **Learn a rule order (a global order, or a priority per rule)** — why: no better global order was found; the one signal left on the families was per family (sbo3 under size first), and the families are gone (2026-10-23), so a learned order would start from the streams. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Rule order"), `docs/tier-cycle/` ("Operand order"); also `docs/learned-vs-fixed.md` ("Moving parts to learned: candidates", the rule-order row). Status: parked.
- **Learn which rule wins at each overlapping pair, or complete overlaps Knuth-Bendix style so order stops mattering** — why: needs a critical-pair finder, or is "most work"; the pooled library had about 1000 critical pairs (overlaps are still found by `rule_overlaps`, `crates/church-bv/src/rewrite/rules.rs`). Trigger: none stated. Evidence: `docs/tier-cycle/` ("Rule order"). Status: parked (joinability units and the critical-pair finder were built, then deleted with the pooled library on 2026-10-23; tag `v0.2.0` has them).
- **On a cycle cut, return a canonical cycle member (for example the `show()`-least term visited)** — why: it would let both sides of 59 of 101 floor laws meet, but the bounded join removed the whole floor, including the 37 cmp3d permutation laws a canonical member would not reach. Trigger: none. Evidence: `docs/tier-cycle/` ("Completion on the floor"), `docs/tier-cycle/` ("The bounded join removes the floor"). Status: decided against (superseded by the join). A learned table of class representatives does the canonical job differently: each class's smallest enumerated term, not a cycle member ("A learned table of representatives: the probe"; candidate 4 in `docs/learned-vs-fixed.md`).
- **A tighter exact gain bound: no size term for stragglers touched only by joins** — what: in `Rounds::pick`, count a
  straggler's size only when the candidate's left side matches a rewriting item of its trace that it would come before.
  Why parked: exact (argued from the code, one mine checked) but small: on w1's mine 0 it cuts 4.5% of the candidates
  reaching the winner's gain and 0.3% of their laws, and no size tightening can cut more than 1.5% of the laws; nor was
  any cheap exact bound on the fix term found (same section, g3). Trigger: scoring cost per law becomes uneven
  enough that the cut candidates are the costly ones (a timed replay shows it). Evidence: `docs/tier-cycle/`, "Where a mine's
  scoring work goes, and how much of it is cut", e1. Status: parked (measured, not built).
- **Scoring's rule table as an overlay of one rule on the worker's table** — what: look a candidate's one rule up beside
  its worker's round table, merged at each lookup (`docs/runs/2026-11-28/patches/overlay.patch` on f126bf5). Why: exact,
  but it retired 7.6% more instructions on w1's mine 0, the merged lookups costing more per step than a rebuild; the
  per-scoring rebuild is gone anyway, replaced by inserting the rule into a copy of the round table (`docs/tier-cycle/`,
  "A scoring's table as the round's table plus one rule"), 8.2% less work. Trigger: none left while the copy is
  cheap; the copy of the round table is 1.1% of a mine's samples (y2), so a shared or copy-on-write table only if that
  share grows; then first try applying the rule to a per-worker copy and undoing it after scoring (lookups untouched,
  about 1.0 of the 1.1%; needs `with_rules` to check identity by pointer and an exact `join_key` undo log), decided by a
  timed pair, since the copy's cost is memory stalls, not instructions. Re-surveyed 2026-11-30 (m1): three more overlay
  shapes, gapped order keys among them, all pay j1's per-lookup merge. Evidence: `docs/tier-cycle/`, "j1: serving a
  scoring's table as one rule over its worker's table for the round". Status:
  decided against.
- **Cheaper join searches: an early cut of failing searches, and a two-level match index** — what: the two levers left
  of the 2026-10-18 join survey. Why parked: each was bounded. Failed searches were 26% of salt 6's cmp3d mine's search
  time (23-48% in mines with extras), so an early cut saved at most about a quarter (the gain bound saves no time); a
  two-level match index saves at most about 10%. That bound no longer holds with `lt` on top: on w1's 728 `lt` extras
  failed searches are 463 of a mine's 466 s of searches (99%), at 25x the searches (`docs/tier-cycle/`, "Where a mine's scoring
  work goes, and how much of it is cut", y2), so a cut that fails a search early bounds that time,
  not a quarter of it: at most about half of such a mine's CPU, `join_search` being 49.9% of the profile of one w1 mine
  (same section, c1). Built from the same survey: the interner's per-thread cache, lazy join
  steps (7ee55b3), the stages' loops in lanes (397dcf2), lock-free interner reads, the size bound before matching and
  the interner's hash tags (8de04c1, 2de4854), and the spine deferral (eabd8d5). The operator-invariant cut fired 0
  times (run `2026-10-18-join-count`), and join memos shared by a loop's two mines run in separate processes: both
  decided against. Trigger: join cost becomes the limit; at 4950 large extras the join is 67% of a sweep's busy samples
  (run `2026-10-26-cu14-d3-prof`); met with `lt` on top (w1: job CPU 10908 s against 578 s). Evidence: `docs/tier-cycle/`, "The miner sees the join", "The interner's
  per-thread cache", "Where an extras mine's time goes", "Lazy join steps, and sweeps in lanes", "Counts behind those
  levers". Measured with `lt` on top (`docs/tier-cycle/`, "Where a mine's scoring work goes, and how much of it is
  cut", g1): an exact floor abort of a scoring saves 2-4% of its join terms; a lower visit cap for scoring cuts
  the failed searches' terms 24-61% at caps 70-30, but loses 11.5-50% of the meets. Gated (i1, same section): a scoring
  cap of 50 (the default since 44b0c00, decision m1; `miner/rounds.rs#score_visit`) cuts walk 49-57%, job CPU 7-19% (salts 4-6, quiet), and over salts 1-6 raises held-out M 0.8-3.8%. Status: parked (not built). The join
  levers tried and decided against, each exact:
  (a) *the step's whole term made only when expanded* (branch `lazy-view` on origin, a7eccef and 984bde2; patches
  `docs/runs/2026-10-18/patches/lazy_reach.patch` and `lazy_at.patch`, applying on d7cf8b9 in turn): slower than
  `main`, since every comparison walked both derivations (runs `2026-10-18-lview-ab`, `-lview2-ab`; "The three levers,
  tried");
  (b) *a 2-way interner thread cache*: at the same 512 KB, hits 74.0% to 77.5% (4-way 79.7%), most misses capacity
  (runs `2026-10-18-cache-ways`, `2026-10-17-op-cache`);
  (c) *nested join steps inner first* (b7bb853, reverted): more searches met, but the rules it mines cost more; under
  `JoinStep::order`'s guard every order-free trace (canonical, all shortest paths, one canonical path per pair) costs
  more than the skip saves (runs `2026-10-20-inner-gate`, `-guardin-gate`, `-canon-gate`, `-split-exact`,
  `-pair-exact`, `-pair-cost`; "Nested steps inner first only");
  (d) *skipping the step that undoes the one before* (07e3416, dropped): about 4% more job CPU on top of the spine
  deferral (run `2026-10-19-spine-back-quiet`, `docs/runs/2026-10-19/patches/undo_skip.patch`);
  (e) *a repeated-variable pre-check before `match_pat`*: at most 15-28% of the matcher's node visits; `PatIndex::get`'s
  depth-2 pair check replaced it (75d4b99; runs `2026-10-19-rep-var`, `-shallow-eq`, `-pairs-quiet`; "What a
  repeated-variable pre-check would save", "The depth-2 pairs in the index").
- **The miner's serial main thread: evaluate the chosen set in parallel** — `affected` (`TraceIndex` on the scoring threads, run `2026-10-18-aff-index-ab`) and the winner's rivals (through the round's worker queue, `2026-10-18-rivals-pool-ab`) are built, both exact. Before the rivals moved, `state` was 25% of the main thread's samples (`2026-10-18-aff-prof`); evaluating the chosen set in parallel can be exact (surveyed 2026-10-18, not built): every memo entry is a pure function of its key under the round's rules (`rewrite_memo` stores no entry that ran the budget out or cut against a term further out, and debug builds check each replay with `check_replay`; `join_eq` stores `join_search`'s result and the terms it examined, and serves a failed one only while the join store has no path for the pair, 60d8116: the store is then an input too, so a parallel evaluation reads one store), which is what already lets `state` reuse a filtered seed. So give every worker the whole filtered seed, split the laws over the workers, and merge the grown memos by union (two entries for one key are equal); each law's evaluation is then the serial one. It needs the memo's `Rc`s (`PlanRc`, `Rc<Rewritten>`, the join entries' `Rc`) made `Arc` or copied per worker, and the gain is small: `state` was about 3.4 s of a ~100 s sweep. The winner loop's own 12% is the thread parking on results, not work. Why parked: small gain for an `Rc` to `Arc` change across the memo. Trigger: sweep wall matters and a re-profile shows `state` as most of the one-busy-thread wall. Evidence: `docs/tier-cycle/`, "Where the sweep's wall goes"; `state` in `crates/church-bv/src/miner/rounds.rs`. Status: parked.
- **Serve met joins from the join store only, keeping the memo's join entries for failed searches** — why: the memo's join entries also hold failed searches, a worker's repeats within one candidate (its store copy is read-only) and the main thread's seeds across rounds, so they cannot simply go; only the met entries overlap the store, and how many memo hits they are is not measured. Trigger: a count of memo join hits split by met and failed, and by main thread and worker, shows met hits on pairs the store serves as most of them. Trigger met by count 2026-10-21: 88.1% of memo join hits over cold:cmp3d salts 1, 3, 5 (run `2026-10-21-hit-probe`). The merge still removes no concept: the memo stays for failed pairs (3.5%) and the workers' unserved repeats (8.4%), and a served path can differ from the memo's plan. Evidence: `docs/tier-cycle/`, "Whether the memo's join entries can go" and "Memo join hits by kind" (2026-10-21); `RewriteMemo::joins` in `crates/church-bv/src/rewrite/rewriter.rs` and `join_eq` in `crates/church-bv/src/rewrite/join.rs`, verified 2026-11-22. Status: decided against (x3, 2026-11-22): the memo stays for failed pairs and unserved repeats either way, so serving met pairs from the store alone adds a second path for 88% of hits and deletes no concept.
- **A class table to size 11 (s3, u1)** — what: `classes.rs` `SIZE` 11 on the size-9 key (`docs/runs/2026-11-24/patches/table11-classes.patch`) in serving and the held-out check. Why parked: by decision pending; a check takes about 30 s and 4.9 GB of commit against about 2 s, and in the loops' serving too (v1) it lowers held-out M 71% at 1.8x the job CPU and 7.8 GB per process (`docs/tier-cycle/`, "What the floor is made of"). Trigger: a cheaper build of the larger table (built once and loaded, or grown only where served laws need it), or a decision that the cost is worth 60-74% fewer held-out misses. Evidence: `docs/tier-cycle/`, "What the floor is made of" (runs `2026-11-24-s3-table11-band11`, `2026-11-24-u1-table11-bands`, `2026-11-24-v1-table11-serving2`), verified 2026-11-24. A key learned at size 11 did not converge in 30 rounds (b1, same section), nor in 41 before the 12 GB cap (t1, 2026-12-06). By the table alone, size 11 on the size-9 key closes 2830 of the 4000 frozen control laws where a ninth operator at size 9 closes 580 with a 17th of the classes (`docs/tier-cycle/`, "A ninth operator in the class table is table reach, at a 17th of size 11's classes (p1, r1, t1, 2026-12-06)"). Status: decided against for now (y3, 2026-11-25): wait for the cheaper table in the trigger rather than pay the cost.
- **A monotone but adaptive cap for the join (a rule-independent path cost with a per-pair budget, or each pair's depth split frozen under a reference rule set)** — why: the miner keeps met plans under added rules, which is inexact where added rules push a search past `JOIN_VISIT`; no kept plan failed in at least 230000 re-searched hits over salts 1-10, and per-side depth caps were weaker and dearer. Trigger: a question that needs more of the miner's pairs joined than `JOIN_VISIT` reaches (its remaining use, below). The first trigger, `JOIN_CHECK` (`docs/runs/2026-10-17/patches/join_check.patch`, not in the code) finding flips or the miner's and serving's views of the join disagreeing, was met 2026-10-18: with extras on, `JOIN_CHECK` finds flips (up to 65 per lane worker in salt 1's cold:cmp3d loops, run `2026-10-18-join-check`), and the inexactness makes the miner's choices depend on scheduling (fixed 2026-10-18 by scoring each candidate from an empty memo, `docs/tier-cycle/`, "Fixed by a memo per candidate"). Evidence: `docs/decisions/2026-10-17-monotone-join.md` ("Probe result", "Survey", "Survey 2" and "Probe of survey 2", 2026-10-18: a bound of 4 size-increasing steps with a free split between the sides is monotone and meets 99.9% of the visit cap's joins and 62% of its failures, at 4.3-8.6 times the terms reached, 0.66% unknown at a 200000-term safety; modulo AC it costs 1.8 times but loses 21% of the joins; in the miner it ran out of memory at 34 GB; in serving only it changed no loop's M on salts 1-3, and serving's join failures are exhausted small pairs, none at the cap). Status: parked (not built; per-side depth caps 2-4 decided against; the scheduling dependence it was to fix is fixed otherwise, so its remaining use is joining more of the miner's pairs, at 4-9 times the terms).
- **Whether redundant rules pay under the join's cap** — why: Enumo found redundant rules help under node limits; the miner scores rules one at a time, so it values a redundant rule at 0. Trigger: a miner that scores rule pairs, or join failures at the cap that a redundant rule would avoid. Evidence: `docs/decisions/2026-10-17-monotone-join.md` ("Survey: monotone caps that stay adaptive", its closing "Open" line). Status: parked (not tried).
- **A held-out backward pass after each mine: the stream-M arm** — what: after a mine, drop each chosen rule whose removal costs no free laws on a held-out set of larger generated laws (and none of the mine's own), then run the loops on the pruned libraries and compare stream M and loop seconds. Why parked: its frontier side was tried and gains nothing (a disjoint set's free laws move 0 to -6 per family), so only M or cost could pay; the pruned libraries keep 13-18 of 19-58 rules, so the join has fewer backward steps and could be cheaper. Trigger: loop cost becoming the target, or a reason to want smaller libraries (a vocabulary, goal 2 in `ROADMAP.md`). Evidence: `docs/tier-cycle/`, "Does the miner's score rank rules by held-out value?" and "A held-out backward pass, frontier side" (runs `2026-10-22-rule-ablation`, `-held-prune`, verified 2026-10-22). Status: parked (M arm not tried).
- **The join's breadth: backward steps of normalising rules, and the visit budget** — what: every rule also joins backward (`join_eqs`), so a sound normalising rule such as `sub(x, xor(y, 0)) -> sub(x, y)` read backward applies at every `sub` node and spends the 1000-term budget (`JOIN_VISIT`) sooner: with it, 10 fewer of add3's 400 held-out laws are free; at budget 20000 the gap is gone. The budget alone moves held-out free laws by 2-27 per family from 1000 to 5000. Ordering tried (probes, reverted): size-first trades families; depth plus size is better on every count measured (held-out free laws, stream M, job CPU), is now the join's order, and does not remove rule 4's cost (see "Depth plus size on the sweep"). Dropping backward steps by a rule's shape: decided against (the joins lose 205-371 free laws per set). A budget relative to law size (doubling per node from 2000 at cap 11) serves held-out laws as well as a fixed 20000 but costs the mines 3-12 times the job CPU with M no lower (reverted, "A budget relative to law size"). Serving wanted more budget than mining can afford, so it has its own: the held-out check alone at 20000 lowers every ladder arm 24-31% with no law harder, at the same wall time, and 20000 for serving and the check landed 2026-11-24 (gate `2026-11-24-r1-serving-20000b`: held-out M 3780 against 5166, loop M 385 against 447, job CPU 557 s against 553, rules the same in 9 of 9 loops; `docs/tier-cycle/`, "What the floor is made of"). Its converse half was measured 2026-10-28: budgets of 500 down to 100 in the mines alone, serving and the held-out check at 1000, keep held-out M (5166 against 5340 at 100) at 21% of the job CPU; budget 0 (no join in the mines) is no better than 100 and probably worse (loop M, band 11), and 100 at n 688 is level with 250 there at 45% of its op count (56% of its job CPU on salts 1-2; salt 3 ran under heavy load) (`docs/tier-cycle/`, "A join budget for the mines alone", runs `2026-10-28-mjv-*`). Why parked: the stream's M does not move; only held-out serving gains (55 of 2589 laws from 1000 to 20000). Trigger: the frontier (tag `v0.5.0`) as the score, where larger laws make the budget matter, or join cost becoming the target. Evidence: `docs/tier-cycle/`, "Why a sound rule costs the join: the visit budget" and "Ordering the join by term size", "Depth plus size on the sweep; dropping backward steps" (runs `2026-10-22-join-visit-2`, `-join-order-2`, `-join-order-b`, `-jsf-sweep-0`, `-jsf-sweep-2`, `-join-back-1`, `-join-back-2`, `-join-budget`, `-join-budget-rel`, `-rel-sweep-2000`, verified 2026-10-22). Status: decided 2026-10-30: 100 at n 319 (n 688 costs 1.45x the base's job CPU for 8.5 more points of held-out M); landed as the default 2026-10-30 (gate `2026-10-30-land-mine100`: held-out M 5166 against 5340 at 22% of the job CPU); serving and the check at 20000 landed 2026-11-24. Still parked: the backward steps' cost.
- **One rule per left side within a mine (drop, or replace on a second)** — what: `RULEMINER_NODUPLHS` drops candidates whose left side has a base rule, but a mine may still choose a second right side for a left side it chose this mine (a rival's sibling stays a candidate). Either drop such candidates or let the second replace the first. Why: 30 of gen-warm-fix's 2320 mines did it (24 at +0 fixed, a size gain, mostly `add(0, x) -> xor(0, x)` then `-> x`; 6 at +1), so dropping them would lose real gains. In all 6 +1 cases the second rule's right side sorts first in `run_order`, so it shadows the first in rewriting and the first only gives join steps. Serving each loop's later batches without the shadowed rule changes M in none of 12 batches (join reach -1.7% to +1.5%). So replacing would cost nothing measured and gain only tidier libraries, at the price of a swap move in `pick`. The exact-duplicate guard (`by_bound`, `best_rival`) closes the hang route either way. Trigger: library size or readability matters, say a proposer trains on mined libraries. Evidence: run `2026-10-22-gen-warm-fix`, mine logs and an A/B of `search::rule_set_kernel_check` (2026-10-22). Status: decided against.
- **Runner-up lookahead failed on sweeps; why is a guess** — why: it changed nothing on the cmp3d loop and lost on most sweeps; the explanation (a runner-up is a different rule) is untested. Trigger: none. Evidence: `docs/tier-cycle/` ("Lookahead over runners-up too (negative, removed)"). Status: decided against (its explanation untested).
- **Derivability prune on the mined library (Ruler/Enumo style)** — why: tried, negative. Trigger: none. Evidence: `docs/tier-cycle/` ("Derivability prune (negative, 2026-10-10)"). Status: decided against.
- **The counting screen is weak on 0/1-valued pairs** — what: in scoring mode `machine_fallback`
  (`crates/church-bv/src/rewrite/join.rs`) counts a pair the machine can parse as proved unless `differs_in` finds a
  difference among the screen's first 16 inputs. That is enough for words, which differ almost everywhere when unequal,
  but two `lt` roots are 0/1 values and can differ on few inputs, so an unequal pair can be counted. Why parked:
  count-only credit is followed by a full check (the lt-word spike's item 5 sample), and the screen's miss rate on such
  pairs is unmeasured. Trigger: item 5's sample finds a counted law that fails its full check, or a count verdict that
  rests on `lt`-rooted pairs. Evidence: the lt-word branch's final review (2026-11-20); `docs/tier-cycle/`, "`lt` as a word pays on its own laws, counted only (the lt-word spike, 2026-11-20)",
  "Item 5" (all 30 sampled counted laws built, 2026-11-21). Status: parked, trigger not met.
- **The class table's `lt` sort, and table steps over a nested `lt`** — what: the class table (`classes.rs`) keeps its
  `lt` sort flag and gives a term with an `lt` below its root no usable step. With `lt` as a word the kernel no longer
  needs the flag; what it still does is keep `lt` classes out of the operand representatives, so the enumeration never
  puts an `lt` under another operator. The machine prover keeps its root kind for good: its `lt` outputs the borrow
  into each position, so the comparison exists only after the last bit, while `lt_word`'s bit 0 is that comparison
  (LSB-first, it is not causal). So `Machine::parse` rejects an `lt` below the root, `moore_encoding` refuses an `lt` root
  against a word root (`Machine::comparable`; a stream-equal word such as `xor(xor(x, y), sub(x, y))` is not word-equal),
  and the only mixed laws a latch construction could add are ones whose comparison reads bit 0 alone. Why parked: by
  decision i1 (2026-11-22, survey f1, machine survey j1): dropping the flag moves the table's key, every held file and
  `the_full_table_is_pinned` and invalidates every recorded held-out M, and its one effect, `lt` operands in the
  enumeration, is the miner half's question. Trigger: the miner half (below, "Serve `lt` on top by default") is taken up,
  or a key regeneration is needed anyway. Evidence: `crates/church-bv/src/machine.rs` (`Machine::step`'s `lt` arm,
  `tree_proof`, `Machine::parse`, `moore_encoding`) and `crates/church-bv/src/classes.rs` (the `reps` push), verified
  2026-11-22; `docs/tier-cycle/`, "`lt` as a word pays on its own laws, counted only (the lt-word spike, 2026-11-20)". Status: parked.

## Proof shapes and compiled evaluation

- **BDD checks and cuts in the case lemmas** — what: a native BDD equality check inside conversion (c2), a postulate of
  the `Sort0` Boolean case equations, and a conversion cut that closes a case-tree node by `Refl` when its sides already
  convert. Why: c2 cannot drop the guards and no held-out law needs it; the postulate rests on an unbuilt model; the
  cut's conversion tests cost more than the leaves they save (lemma build 9.6 s to 56-64 s) and its ceiling is about 7.5%
  of the check's wall. Trigger: held-out laws true over the 8 operators that the machine proof cannot reach (c2), or a
  model of the theory with the case equations (the postulate). Evidence: `docs/decisions/2026-11-30-a-more-novel-kernel.md`,
  "A conversion cut in the case tree (k1, 2026-11-30)". Status: decided against (2026-11-30).

- **A join continuation at a non-tail `If`** — what: `gate.rs#parse` reads an `If` in any position, and the
  source and the machine both copy the continuation into each arm, so k sequential non-tail `If`s in one function cost
  about 2^k (in the sweep's shape, 11 are `NotCovered` over the work budget); a join shared by the arms would make it
  linear. Why parked: decision g1 (2026-11-16): no term in the repo comes near the cliff, and the joins tried kept a
  trusted branch or made nested `If`s superlinear. Trigger: a census row or hot JIT term with about 8 or more
  sequential non-tail `If`s in one function, or one that comes back `NotCovered` over the work budget (a census row
  past a quarter of the cap fails `gate/tests/baseline.rs#census_gate_work` first). Next to it, and not shown to be the same thing: with a call copied into one arm of an `If` the generator's walk of the entry doubles (`31007a8141`; `docs/tier-cycle/`, "The fold step (2026-12-11)"; item TH4 of
  `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`). Evidence: `docs/tier-cycle/`,
  "A non-tail If in the source reading: a spike" (2026-11-16). Status: parked.
- **A proved tail call** (n1's option k1) — what: an `Ins::ReturnCall` with its own meaning, `calls idx fr2 mu ret`
  where `ret` is the activation's continuation, in place of the printer's tail rule. Why decided against (decision i1,
  2026-12-06): the non-self tail-call form is deleted instead, so `Call` always prints `call` and the printer has no
  position rule; `Ins::ReturnCall` (k1) is not needed because no term needs non-self tail-call elimination: `call_cycle`
  rejects every non-self cycle, so a non-self call chain is a DAG whose depth the module size bounds. The k1b spike's
  facts: the patch is about 800 lines, adds a 12th constructor, and moves the two work goldens by up to about 4%.
  Trigger to reopen: a non-self call chain that overflows the wasm stack, or wasmtime issue 8135 landing (the loop-form
  spec's own re-trigger). Evidence: `docs/tier-cycle/`, "A non-tail If in the source reading: a spike" (2026-11-16).
  Cost of `call` in place of `return_call`, timed (q3, run `2026-12-06-q3-call-time2`, twice_inc_5's golden per host
  call of `f`, arms interleaved, best of 15 rounds of 2e7, 43% machine load): `call` 40.2 and 41.8 ns in two instances
  of one module (the A/A), `return_call` 38.7 ns, so any cost is inside the 4% A/A spread; depth is one frame more.
  Status: decided against (2026-12-06).
- **The interpreter overflows the native stack at depth** (2026-12-23, narrowed 2026-12-24) — what:
  `eval` recurses on the native stack for an operand, a condition and an argument and tests no depth, so a recursion
  that is not a tail call ends the process at depth (a stack overflow, not an `Err`). One probe (cargo's test profile,
  opt-level 1, a 1 MiB thread, `(rec f (n) (if (le n 0) 0 (add 1 (f (sub n 1)))))`; run by hand, not recorded) answered
  at depth 1000 and overflowed at 3000. It is reached by a term the JIT declines (a decline entry is interpreted) and
  by `verify`'s samples (arguments up to 12), which run with a checking thread's room on any thread since the build of 2026-12-24 (`crates/tatic/src/gate.rs#with_check_room`; 64 MiB, which a sample deep enough still overflows). From decision l1 (2026-12-23) to the build of 2026-12-24 a call from a thread
  with less room than the engine's Wasm stack limit was interpreted too; such a call now runs compiled
  (`crates/tatic/src/jit.rs#room`), so a call of an installed term reaches `eval` from no thread. The designs tried on the way
  and their measurements are in `docs/tier-cycle/`, "The applied entry (2026-12-21)". Candidate, not kept: `eval`
  answers `Trap` when the thread's remaining stack is under a margin, one rule for every interpreted call. Why parked:
  `eval` is the reference `verify` and the gate's samples compare against, so a change to what it answers is the
  user's. Trigger: a caller that must survive an interpreted call past a few thousand levels. Evidence:
  `crates/tatic/src/lang/eval.rs#eval`, `crates/tatic/src/jit.rs#apply`, `crates/tatic/src/jit.rs#verify`. Status: parked.
- **A short thread's calls cost a second compile and instance, and a thread under 768 KiB pays the fiber on every call** (2026-12-24) — what:
  a term called from a thread with room for the floor limit but not for the engine's is compiled and instantiated a
  second time on the engine at the floor limit (a median 0.29 to 0.32 ms a term on Windows and 1.1 to 1.4 under WSL2 as built, on the first call from such a thread, and 0.51 to 0.63 and 1.7 to 1.8 for the first such term of a process, with a second store), and every installed entry of an engine with a limit over the floor keeps its module's
  bytes for that; a call that overflows the
  floor limit is run twice (83 to 94 ms against 44 to 48 direct at 3 million levels on Windows as built, most of it the fiber's stack, whose pages are faulted in and freed at each call there: wasmtime makes and deletes an OS fiber a call on Windows and takes no stack of the caller's); a thread without
  room for the floor limit calls on wasmtime's fiber, 27 to 32 microseconds a call on Windows as built in a burst, about
  three times the interpreter's time for a shallow call (54 to 274 with gaps between calls in the spike, under load), and 0.49 to 0.56 under WSL2. Why parked: by decision (z1 and
  b1, user, 2026-12-24): no thread or fiber of tatic's own, and no overflow of compiled code that ends the process. Trigger: a caller
  that runs many terms from short threads, or shallow calls in bulk from a thread under 768 KiB on Windows. Evidence:
  `crates/tatic/src/jit.rs#room`, `crates/tatic/src/jit.rs#invoke`; `docs/tier-cycle/`, "The applied entry
  (2026-12-21)" (its bullets on the built short-thread path have the figures). Status: parked.
- **The first compiled call after a gap is slow, and tatic does nothing about it** (2026-12-25) — what: the first call of an
  installed term after a gap in which its thread was interrupted takes 4.2 to 13 microseconds against 0.20 to 0.30 back to
  back (a 5 ms gap, Windows, under the CPU lease; higher under load under WSL2, not clearly so on Windows), and the second call
  0.34 to 0.55. The probes since take the cost to be memory left alone, not the applied entry or wasmtime: a chase through
  memory slows after a gap where a loop on registers hardly does, 256 dependent reads beside a stream cost about a seventh as much after a 1 ms
  gap under the lease when the lines are read again every 100 microseconds during it, and a stream through 64 MiB on another
  core makes those reads 3 to 10 times dearer; with no neighbour, where the gap is dear, from a quarter to three quarters of the cost under the lease (all of it in one run not under it) is in those reads when each is timed, and with no neighbour none at the timed call's entry. What takes the lines from the core's own caches is not found. Why parked: nothing
  tatic does is shown to cause it, the one remedy seen (using the lines during the gap) needs a thread that never sleeps, and
  no caller measured makes calls milliseconds apart where ten microseconds a call would count (this session's reading, not a
  user decision). Trigger: a caller whose calls come milliseconds apart and whose time per call matters at that size.
  Evidence: `docs/tier-cycle/`, "The applied entry (2026-12-21)" (the bullet on the built short-thread path and the gap test,
  and the bullets after it). Status: parked.
- **A cycle-counter probe for the gap is written and not run under the lease** (2026-12-26) — what: three tests that read the core's own cycle counters beside the gap probes (`rdpru`, which user code may run on this machine), to tell a lower clock from more cycles in the no-gap arm that reads slower after the stream arm, to count the timed probe's share of the gain in cycles, and to test whether running the work's code, its twin, or reading its code as data during the gap removes its first-run cost (session items s2 to s4 of 2026-12-25). One trial at 83% total load with the probe's CPUs about 100% busy, not a finding: in that arm the fixed work took 311 to 321 ns against 281 to 301 in the other no-gap cases with the same 1,036 to 1,080 cycles, at 0.99 cycles a reference cycle against 1.05 to 1.08, which points at the clock. Why parked: in a 3-hour wait the machine looked quiet three times and the lease run was refused each time (a game and other sessions on CPUs 8 and 9), and under load the gap figures mean nothing. Trigger: a machine quiet enough for the CPU lease; then apply `docs/runs/2026-12-25/patches/k_probe.patch`, `m_probe.patch` and `n_probe.patch` beside it, and run `docs/runs/2026-12-25/scripts/n_run.sh` with `-Timed -Affinity F00`, read by `docs/runs/2026-12-25/scripts/n_summary.py`. Evidence: `docs/runs/2026-12-25/n_loaded_speed.txt` (runs `2026-12-25-n-pru`, `2026-12-25-n-loaded`, and `2026-12-25-n-loaded-2`, not saved; refused: `2026-12-25-n-win-timed-a-1` to `-3`). Status: held for a quiet machine.
- **The guard by class costs a table for each guarded owner and 8 to 29% of the gate's work** (2026-12-23) — what: a
  closure call whose class holds its own function tests for it ahead of the `call_indirect` and calls itself directly
  (`jit/lower_wat.rs`, and `Dispatch::without` in tatic-wasm's `machine.rs`; built by decision f1), so a tail call through a closure that may be the caller
  takes no frame: the continuation-passing loop that trapped from 3 million levels answers at 10^8. The call's table is the
  class less the owner, so a class called by a member and by another function takes two tables where it took one, and one
  class with about 100 guarded members, or 51 continuation-passing loops in one module, passes `MAX_TABLES`. Gate work rises
  8.3 to 28.7% on the 16 of 24 probe terms with a guarded site (9 to 20% on a family of m such loops), which moved that
  family's terms of 27 and 28 loops from installed to `NotCovered` over the 2^21 budget. In the four families tried, no term was found that the
  unguarded tree installs and the cap now declines. A variant that guards tail sites alone (h2, spiked, not built) leaves
  the terms whose guarded sites are not tails at the unguarded work and tables, for a larger trusted part (17 lines added
  and 6 removed over the built one) whose reading of a site depends on the table the lowering names, and a gate that no
  longer forces the guard. Why parked: the guard was built by decision (f1, user, 2026-12-23) and its cost measured after;
  with the costs in hand the user kept it over the variant (j1, 2026-12-23).
  Trigger: a target term the work budget or the cap declines for the guard. Evidence:
  `docs/tier-cycle/`, "The applied entry (2026-12-21)", the bullets "The guard by class in the tree" and "After the guard: a store for each entry, and guarded sites with several arguments"; verified
  2026-12-23. Status: parked.
- **The Rec expansion declines a base that holds its eta redex** — what: `jit/specialise.rs#expand_recs` returns `None`
  when the base holds an expansion's eta redex `\a b. R a b` of its own (a scan of the base, each lambda compared
  rewritten, as the checker meets it: there is no replay in the expansion, the checker is the replay and would contract
  it too, missing the base). The decline that a base `I (\..)` once caused went with the `I` (S3, 2026-12-16). Why
  parked: by decision (a1, s3 spec D0a, w1 2026-12-10); the fix is a second checked trace taking the base to its
  stripped form, which removes the decline and needs an eta pass outside the expansion (not built). Trigger: a term that
  loses an install to it outside the m1 template `eta-expanded-param/rec-flat/rec-flat` (left declined by decision o1,
  2026-12-17, and still the only one in the sweep of 2026-12-19; no other seen in the built pipeline: the survey's fold without distribution stopped 198 census
  terms, whose sources compile unexpanded, `docs/tier-cycle/`, "The fold step (2026-12-11)", t2, 2026-12-10). Evidence:
  `jit/specialise/tests.rs#expand_recs_declines_a_base_that_holds_an_expansions_eta_redex` (renamed from
  `curry_declines_a_base_that_holds_an_expansions_eta_redex`, S3). Status: parked.
- **Eta at the entry as a checked step** (decided against 2026-12-21) - what: a checked step that eta-expands the entry's own body, valid only at the root, so a positional side condition in the checker serving only the entry. Why: the install's claim is about the call, and `verify/spec_check.rs#applied` makes the call the source with no such condition (`docs/superpowers/specs/2026-12-21-applied-entry-design.md`). Evidence: `docs/tier-cycle/`, "The applied entry (2026-12-21)". Status: decided against.
- **The straight-line gate's leftovers (v0.7 final review)** — what: the arm part is fixed (`shape` starts each `If` arm from an empty stack, `machine.rs#if_arms_start_empty_and_leave_one_word`, 2026-11-12; `Loop` is gone since v0.8); left: Goal 4's 8 table edges run ignored (`op_table_agrees_at_n64_on_all_edges`, 4-6 s, nearly all `Mul`; why parked: too slow for every run; trigger: a change to the operator table), and `negative_literals.wat` pins the printer's negative literals (both 2026-11-08). Nested `Mul` and the post-`grow` rerun were measured 2026-11-08 (doc 15, same section): no rule needed. The slow statement build was `karrow`'s nested shifts, fixed 2026-11-08 (doc 15, same section); the check is now the gate's cost. Evidence: doc 15, "The gate's costs, and the rules they triggered", verified 2026-11-08. Status: parked.

- **The gate's time on an operator swap that changes nothing** — what: `redundant_arithmetic_recursion` (`n * 8 + 0 + f (n - 1)`) with its first `add` swapped for `sub` (`x + 0` to `x - 0`, the same function) neither settles nor fails inside 60 s (killed, not run to completion; whether the time is in the walk or the kernel check is not yet told apart); a swap that changes the function is refused in milliseconds. Why parked: found while pinning S2c's operator-swap carriers (T11); a gate with no deadline on an equivalent mutant is a time risk, not a soundness one (nothing is accepted). Trigger: a gate target whose lowering emits an identity operand, or a deadline on the gate's run. Evidence: found on 2026-11-11 by the swap test of that day; `gate/tests/gate_mutants.rs#every_row_has_an_operator_swap_mutant` now swaps on one straight-line carrier, `(lam (a b) (OP a b))`, which has no identity operand and so cannot meet such a swap (2026-12-26). Status: parked.

- **Dated census files no longer replay** — what: `census_replay` and `census_containment` assert each stored row's hash, and every term holding an operator changed hash when the operator became its row's name (2026-12-26), so a census file written before that day fails at its first such row. Why parked: no tool at HEAD writes a census file, and the tests are ignored and run by hand. Trigger: a gate change that needs a per-term A/B over the census rows. Evidence: `gate/tests/replay.rs`, `gate/tests/closure_containment.rs`, verified 2026-12-26. Status: parked.

- **The fuzz families do not draw the new operators, and few draw a comparison as a value** — what: the generators (`testing/fuzz_gen.rs`, `testing/ir_fuzz.rs`, `tests/syntax_fuzz.rs`, `verify/typing/tests.rs`, `gate/tests/typed_family.rs`) draw from `add sub mul div mod lt le eq` only, so `lt_u`, `shl`, `shr_u`, `or`, `and` and `xor` are reached only by the operator table tests, the swap test, the 25 routines and hand-written terms. `ir_fuzz.rs` and `fuzz_gen.rs` outside `gen_redex_rich` keep a comparison in an `if` condition; `gen_redex_rich` (`lt` only), `syntax_fuzz.rs` (which only reads and prints), `verify/typing/tests.rs` and the typed family (at `CMP_PERCENT`, 2%) place one where a value is wanted. Why parked: changing a generator's lists moves every pinned draw. Trigger: a decline or a bug the 25 routines and the operator table tests did not reach. Evidence: the operator lists of those files, verified 2026-12-26. Status: parked.
- **`Call` without sort operands (the spec's O1 shape `[unpack, idx, rest]`)** — what: `Call`'s constructor keeps the explicit binders `[A, S, unpack, idx, rest]`. Why parked: the kernel has no implicit arguments and the stack type `S` depends on the call's arity, so the operand-free type is not expressible (D3's fallback; `call_constructor_types_with_sort_binders` in `machine.rs`). Trigger: a kernel with implicit arguments, or a program encoding where `S` is fixed. Evidence: `crates/tatic-wasm/src/machine/prog.rs#Ctor` (2026-11-11). Status: parked.
- **The type system, taken as a whole** — why: `typing.rs` is the one type check left (compile's `ArityUse`, the provers' `Denoted`, the kernel's `Clo_k` encoding and `calls_a_parameter` went with the model provers in the commit `proof: delete the model provers`), but the compiler's own arities and the gate's per-site callee classes (`gate/reach.rs`) must still agree with it, and `try_compile`'s IR has no `let`, so it emits one copy of a shared subterm per use and declines terms over 16384 nodes as a tree. Trigger: a disagreement among those three found by a test or a reader (the earlier trigger, the proof gate relaxed, no longer applies: there is one prover); the next step is then a typed IR that `ir::check` checks, closing the arity and Int-vs-closure agreements for compiled code in one place. Evidence: `docs/related-work/` §44, §46 (B5), §47. Status: parked.
- **A step budget for the JIT's evaluation of its own sample inputs** — what: `jit.rs#JitEngine::verify` runs `lang/eval.rs#apply_term` (no step, fuel or time bound) and then the compiled code (wasmtime `Engine::default()`, no fuel) on the fixed battery `jit.rs#sample_arg_vectors`, inputs the caller never chose; a term that loops on one of them hangs `apply` even on an input it answers at once (`(rec f (n k acc) (if (le n k) acc (f n (add (mul k 2) 1) (sub (mul acc 3) k))))` loops on the sample `[5, -1, -3]`, so `apply(5, 5, 5)` never returned, 2026-11-11). Fix if reopened: a budget inside `eval` returning a new `EvalError::OutOfFuel`, used by `verify` only (`apply_term` stays unbounded for the caller's own input), exhaustion declining the install as `FailedVerification`, sized from the corpus's worst sample (the sum loops take at most 151 iterations); optionally wasm fuel on `verify`'s compiled runs. Why parked: by decision (2026-11-11), while v0.8 runs; no corpus term loops on the battery today (the `n <= 0` guards end on every sample; an `n == 0` guard would loop on `n = -1`). Trigger: any term whose samples loop (a held-out, user or REPL term hanging `apply`), or a guard of the `n == 0` shape entering the corpus. The REPL's `:let` runs the same unbounded `eval` once per definition (`crates/tatic/src/bin/repl.rs#define`), so a diverging definition hangs at its `:let`. Evidence: runs `2026-11-11-z6-hang-probe` and `2026-11-11-z6-hang-probe2` (eval capped at 2M iterations; stack `eval <- apply_term <- verify <- try_install <- apply`); also unbounded but caller- or test-chosen: `testing/ir_fuzz.rs#run_reference`, `bin/repl.rs`. Verified 2026-11-11 at 6082aba. Status: parked.
- **One tree per side for all of a law's `F_j`** — why: saves only the splits, at most about 7% of reduction work (about 1.3-2.6% of a sweep), before the conjunction leaves' own checking cost. Trigger: "unless the split cost grows" / a new proof shape. Evidence: `docs/tier-cycle/` ("Leaves stated evaluated, or one tree per side: neither pays"). Status: parked.
- **Delayed substitution (suspended instantiation in the kernel)** — why: bound of about 20% of busy samples counted generously, about 5% counting new nodes only, before losses; adds a trusted constructor every reader must force. Trigger (the gate, restated as a net bar: a saving over about 15% of ticks net of the suspensions it builds): probed 2026-11-22 and 23 at 15-18% of ticks unread, 1-6% net at the measured c; the bar needs c under 0.03-0.07 of a call, so even c in time (unmeasured, about 0.25 if a suspension ran at average IPC) misses it; reopen on a workload whose unread share clears the bar at the measured c (over 28-30% of ticks), a suspension near free, or a kernel that drops hash-consing. Evidence: `docs/tier-cycle/` ("Design note: delayed substitution"; "The gate's probe: unread instantiation work is 15-18% of the work count, an upper bound sitting at the gate (probe, reverted, 2026-11-22)"; "Net of the suspensions it would build, delayed substitution saves under 9% of the work count, and nothing at half a call per suspension (probe, reverted, 2026-11-23)"; "A suspension costs 330-360 instructions; that is 0.15 to 0.70 of a call, which straddles the kill line, and about half a call by inference, which is past it (f1, tax patch, reverted, 2026-11-23)"; "A call costs 840 instructions, so c is 0.37-0.39: past the kill line on both workloads, under the hard kill, and the net is 1-4% of ticks (g2, callgrind, tax patch, reverted, 2026-11-23)"). Net of suspensions: 6.6-8.7% at a quarter call each, about 0 at half; g2 measured c at 0.37-0.39 (0.33-0.34 without the memo insert), past the pre-registered kill line on both workloads and under the hard kill, for a net of 1-6% of ticks. Status: decided against (2026-11-23, h1).
- **Reopening the kernel speed-up thread** — why: every work-avoiding lead was measured and closed; 72% of reduction work under `conv` is gate terms on concrete bits. Trigger: a new proof shape (fewer leaves, for example a symbolic per-gate lemma in place of `lemma_n`'s 2^k trees) or a cheaper evaluator. Evidence: `docs/tier-cycle/` ("Kernel speed-up thread: closed"). Status: parked.
- **Head-first `conv` shortcut; substituting a spine's arguments at once** — why: same-head pairs carry 7% of the reduction work and the argument checks cost 1.17 M visits to save 0.20 M; the spine case is a small part of the 8.4%. Trigger: none. Evidence: `docs/tier-cycle/` ("What `conv` reduces, and the type checker's own substitution"). Status: decided against.
- **The formalised Wasm target machine's remaining obligations over Church bit-vectors** — what: the `add`/`sub`/`mul` laws not yet proved (`sub x x = 0`), `lt_u`/`gt_u`/`le_u` as circuits with their lemmas, closure packing (P1/P2), the allocator and 32-bit arithmetic, memory read-over-write, and the memory-size questions (4 GiB, `memory.grow`). Why: by decision, "consumers decide the next lemma; no speculative circuit library" (§90); D3, D1, D2, H3, `good_add` and H4 are built (`crates/tatic-wasm/src/encoding/`). Trigger: a consumer (the target machine's statement, or a JIT lowering) needs one of them; v0.7's gate (`crates/tatic/src/gate.rs`) is now such a consumer and has needed none of these so far. Evidence: `docs/superpowers/specs/2026-09-30-bitvector-interface-design.md` §8 ("Open questions") and §90 ("H1 direction: laws over circuits"), verified 2026-10-24; path re-verified 2026-11-10. Status: parked.
- **A shared laws crate, and the table step outside tests** — what: a laws crate holding the law statement and a prover that returns an error where church-bv panics, and a `Laws` the shipped engine fills, so the class table step runs outside tests. Why not: the step was deleted in v0.18. On compositions of the 25 routines it fired across the seam on 13 of 1,075 as the engine specialised; under the routines' own laws substitution paid only where a parameter is used once, which needs no law; and it was the one kind of the checker that held only for a typed term. Evidence: `docs/tier-cycle/`, "The class table step (2026-12-27)" (what it measured on the 25 routines, the census and in machine code), "The table step on compositions of the routines (2026-12-28)", "What the table step adds on compositions, apart from substitution (2026-12-28)", "An operator argument used once and first is substituted, and the table step is deleted (2026-12-28)"; the step's code is at tag `v0.17.0`. Status: decided against (2026-12-28).
- **Compile hot transformations, with learned compilations (lowering rules mined by target cost)** — why: not built (the first half of its trigger, the operators and a workload, landed in v0.16, tagged 2026-12-26; the class table as a checked step of the specialiser landed in v0.17, tagged 2026-12-28, in tests only, and was deleted in v0.18); the base was probed twice (lowering templates are provable as kernel laws; M-scored and size-scored mining pick different rules), and the mined rules do not fire on the JIT's programs (option A's result, 2026-10-17): the mined `add`/`sub` rules fire on one node of the JIT's benchmark terms and save no instructions, the class table saves one operator (a planted `x + 0`), and on a hand-written depth workload (Hacker's Delight) the fixed table, not the mined rules, does the rewriting. Goals 1 and 2 of `ROADMAP.md` meet here. Trigger: workloads with arithmetic depth in the JIT's own terms (the specialiser does not produce it by inlining on the corpus, 2026-11-01), which first needed the JIT's `PrimOp` to gain the loop's bitwise operators and shifts (it has them since v0.16: `and`, `or`, `xor`, `shl`, `shr_u` and `lt_u`, with the 25 routines of `docs/corpora/hd-own/cases.txt` as the workload), and a consumer for a width-64 rule (the class table was the first, as a law the gate proved at width 64 for the specialiser's table step: v0.17, in tests only, deleted in v0.18; there is none now). The width bridge itself was shown by a reverted probe (37 of 37 rules and compiled-program equivalences proved at n = 64; signed `lt_s` not shown): `docs/tier-cycle/`, "Compiled evaluation, the wasm JIT and a formal target machine (2026-10-13 to 10-17)", paragraph "Mined rules at width 64". Rechecked 2026-11-19 against v0.8 to s3 (before v0.16): neither half fired; the JIT had gained control and closure shapes, not arithmetic. Evidence: `docs/tier-cycle/` ("Compiling hot transformations, with learnable compilations"; "Other ways to join the JIT and the loop"). Status: parked (not built).
- **Native ISA semantics below wasm (option D: Sail models of Arm-A and RISC-V)** — why: ISA models are large and the native code is Cranelift's; Crocus already verifies Cranelift's lowering rules, so this is not a part to rebuild. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Formalizing the target machine"). Status: parked.
- **Closure specialisation's V1 and C: hoisting loop invariants (a `Kind::HoistInvariant` step) and a kernel proof built from the specialiser's trace, then policy tuning** — why: only V3 was planned and built (b03dc96 ... a873411, plan `2026-09-24-closure-specialisation.md`); C and V1 need a kernel-proof strategy for specialised terms of their own: the model provers they were sized against (`prove_tail_recursive_universal`, whose `Ev` families V1 would have related) are deleted. Trigger: a JIT program whose specialised form has to be kernel-proved equal to its source (goal 1), or benches showing the specialiser's policy costs. Evidence: `docs/superpowers/specs/2026-09-24-closure-specialisation-design.md` ("Open questions and future work"), verified 2026-10-24. Status: parked (not built).
- **Strict against lazy evaluation in the closure specialiser** — why: lazy evaluation changes what programs mean, touches every layer and costs thunks on numeric loops. Trigger: when C (a kernel builder that consumes the trace) starts, or if the corpus gains terms with expensive unused arguments. Evidence: `docs/superpowers/specs/2026-09-24-closure-specialisation-design.md` ("Open questions and future work"). Status: parked.
- **A carry that selects** — what: the ripple chain's carry written as a selection, `x ? c : a` (a borrow `x ? b : c`), in place of `or(and(a, b), and(c, x))` (`crates/tatic-wasm/src/encoding/gates.rs#ripple_carry`), so that a sum bit passes the carry below it the caller's own continuations and the chain's normal form is shared between bits. Why parked: the carry is the circuit `add`, `sub`, `lt_u` and the dividers are made of, and the goodness lemmas and church-bv's machine proofs are proved over it, so the change re-proves them all; and no check pays for the stock carry today: the two conversions that did (a shift's two spellings, a closed term against its literal) are carried by rewrites in church-bv's proofs. Trigger: a gate check or a law whose work is mostly a conversion across a ripple chain that no lemma can carry. Evidence: `docs/tier-cycle/`, "The class table step (2026-12-27)", the follow-up on why a ripple chain converts for quadratic work (run `2026-12-27-z4b`). Status: parked.
- **Two other shapes of the shift bridge** — what: church-bv's theorem instantiated at eta-long words (no lemma a shift), and church-bv's shift spelt as the row's own. Why not: the first costs up to 44 times the bridge at the gate and fixes no law of two or three variables tried; the second moves the same conversion into the prover (up to 460 times its work) unless the bridge's lemma is added there too. Evidence: `docs/tier-cycle/`, "The class table step (2026-12-27)"; the bridge built was `crates/church-bv/src/class_laws.rs` (deleted in v0.18, with the step it served). Status: decided against (2026-12-27).
- **A prover that knows what `shr1` means** (a right-shift-aware carry encoding: `Machine::parse` refuses `shr1`, since a
  right shift reads a later position) — v3 (2026-11-24) found it is what the size-11 table's last 3 band-11 misses
  need (`docs/tier-cycle/`, "What the floor is made of"); candidates, for a decision: (a) `shr1` as a one-step lag in
  `Pair::parse` (an extra input, a latch and a valid chain; would delete `shr_mask_eq` and `verdict`'s atomize
  after an A/B; open: how the root gate type-checks), (b) `verdict` falls back to `every_input_law` (additive, width
  4 only, and counting it free brings back the whole-term fallback the lt-word spec removed), (c) a shift normal
  form (two rules and a pass; misses law 2). The prototype for (a) (2026-11-25, same section) encodes all 3 laws and all 121
  band-11 `CLASS_UNUSABLE` pairs, refuses the false controls and matches `interp`; (a) chosen (w1); its masks
  reuse `g.and`, and a lagged pair whose root is a bare variable bit, refused at first (z1), is proved by an eta step since g2 (2026-11-30); the first cut is parse and proof
  only (a1), with deleting `shr_mask_eq` and `routed_rule`'s `shr1` branch after an A/B, and `verdict` dropping atomize
  a later step with its own A/B; plan `docs/superpowers/plans/2026-11-25-lagged-machine.md`. The first cut landed
  2026-11-25 (f228f5f, run `2026-11-25-lag-ab`, same section): held-out NOT PROVED with no mined rules falls 80 to 6
  at band 11, and with every proof built the kernel accepts all 994 it is given (6 laws stay unproved). The A/B shows `shr_mask_eq` still keeps one held-out law at band 15 free of a machine proof, which the lag proves only
  as a machine fallback (M + 1; doc 11 names the law, same section), so deleting it and `routed_rule`'s `shr1` branch (not ablated) is decided against (e1, 2026-11-25): `shr_mask_eq` is a
  rewriting route that keeps a law free of a machine proof. Still parked: `verdict` dropping atomize, and a `shr1` pair with an `lt`, which `Pair::parse` refuses. The class table's representative choice no longer asks the prover: since 2026-12-08 it is the staged rule
  (`docs/superpowers/specs/2026-12-08-staged-class-table-design.md`). Why parked: its own project; under the
  staged table's representatives no held-out replacement is refuted (4118 of 4432 prove, 314 have no verdict; run `2026-12-08-stg-held-prove`). Trigger: the table's serve logs report
  unusable `shr1` replacements that cost laws (about 12% of sampled `shr1` merges are unusable). Evidence:
  `docs/tier-cycle/`, "`shr1` in the class table, its proofs over atoms, and a table's memory" (2026-10-23).
  Second symptom, 2026-10-25: 355 of the 386 stragglers the miner leaves uncovered over the baseline's 30 loops are
  laws the rewriter never closes, and every one has `shr1` (`docs/tier-cycle/`, "Where a loop's definitions should
  come from"; run `2026-10-25-uncovered`). Its size, 2026-10-25: with an oracle admitting every true `shr1` rule the
  miner proposes, M falls only 1718 to 1620 (run `2026-10-25-shr1-oracle`, same section), so a prover alone is worth
  about 100 of M; batch 0's share is out of any rule's reach, and the rest are laws first seen at serve, which the
  miner closes once seen (run `2026-10-25-why-uncovered`, same section). At the loops' width (4) a general
  every-input proof already proves all 219 oracle `shr1` rules, 0.4 s each over three variables (spike 2026-10-26,
  same section, "At the loops' width"), so a `shr1` encoding is needed only beyond width 4. Since 2026-10-26
  `prove_rule` falls back to that proof for rules of at most 12 input bits (ab6f4a7, held-out M -8.7%, same section,
  "Kept: the every-input fallback"); what stays parked is a `shr1` encoding for rules over 12 input bits and for widths
  past 4 (the JIT's). Trigger now: `shr1` rules over 12 input bits that the miner proposes and cannot prove cost M, or
  a JIT program needs a `shr1` proof past width 4 (not met 2026-10-26: one winner in 60 mines, same section, "What it
  leaves unproved"). Status: parked (by decision, 2026-10-23); its width-4 part done 2026-10-26.
- **Cheaper case-tree lemmas for `tree_proof`** (j1, 2026-11-25): the lag's proofs of newly accepted `shr1` rules are
  18.5% of a salt-1 sweep, 53.5% of it the kernel's check of the per-(side, j) case-tree lemmas and 41% building them.
  Candidates, surveyed 2026-11-25 (each report recounted by a skeptic; a throwaway probe at opt-level 1 on 5 laws,
  `docs/runs/2026-11-25/patches/k13-probe.patch` on b1ed76b):
  (t) landed as m1 (2fc61ca, each table's lambda built once in `StepProof`: -17.9% of a salt-1 sweep's retired
  instructions, about 5% of its time by the profile's shares). On m1 `tree_proof` is 14.7% of the sweep: the kernel's
  check 10.8%, the build 2.9% (p1; `docs/tier-cycle/`, "What the floor is made of"). The shares below are from before
  m1. (k1) a leaf is
  `refl` of a bit read from the tables (the probe cut the build 78-90% and left the kernel's work within 1.2%; over
  (t) it adds only 1-2% of the sweep and changes the pinned terms); (k3) one case tree for all j (a nested Sigma of the
  Ids type-checks with no kernel change, but saves 5-14% of the kernel's work, 0.5-1.5% of the sweep, and adds
  concepts). A third candidate, l3 (case-split only on reachable carry vectors), landed with reachable-only Moore classes
  (x2): -5.5% of a salt-1 sweep's retired instructions over m1 (`docs/tier-cycle/`, "What the floor is made of").
  On l3 `tree_proof` is 9.2% of the sweep, its check 6.5% and its build 1.9% (y2).
  Why parked: k1 and k3 by decision (k1 is bounded by the build's 1.9%, since its probe left the check's work
  unchanged; k3's 5-14% of the check's work is 0.3-0.9% of the sweep). Trigger: `tree_proof` growing past a fifth of a
  sweep. Evidence: `docs/tier-cycle/`, "What the floor is made of" (j1, m1, p1, r2, s1, x1, y2), 2026-11-26. Status:
  parked.
- **The every-input proof as the only rule prover** (`prove_rule` would keep `every_input_law` alone and delete its other
  routes: the bitwise case split, the `shr1`-root rewriting, the carry encoding) — why parked: by
  decision, 2026-10-26, on cost: about 0.4 s a rule at 12 input bits against about 87 ms for a winner's proof on cmp3d (`miner.rs`, `play`), and
  16x per 4 bits more, so rules over 13 input bits or more (4 variables at width 4) still need the old routes, which
  splits the prover by size anyway. Trigger: the every-input proof's cost comes within about 2x of the routes' at
  16 input bits (a cheaper case split or kernel evaluation), or a gate shows the old routes prove nothing the
  fallback could not. Evidence: `docs/tier-cycle/`, "At the loops' width, every-input proofs" and "Kept: the
  every-input fallback" (2026-10-26);
  `rewrite/rules.rs`, `prove_rule`. The ablation (`ABLATE=routes`, 2026-11-22: job CPU +63% and +88% on two salts, M and
  held-out M within a few laws) confirmed the cost (`docs/tier-cycle/`, "Kept: the every-input fallback"). Status: parked.
- **Serve `lt` on top by default** — what: turn on `LT_ON_TOP` (lt-word's miner half: the 7 `lt` stream sets, the `lt` held-out set, the gate's held-only mode and the candidate cap counted apart per group of words on top; merged opt-in from branch `ltminer` by decision v1, 2026-11-27), so every run mines `lt` rules. It holds the older boolean-combinations idea too (`lt` results under `and`/`or`/`not`; `docs/superpowers/specs/2026-10-09-boolean-comparisons-spec.md`, "Spike result (2026-10-09): PASSED"). Why parked: it moves every lt-free baseline (with it off a run mines as before the merge, rules the same in 9 of 9, x1). At main's default extras (319 a mine) the control was +0.9%, worse on 3 of 3 salts, and `held_lt` is cut only 28.4%, at 1.6x matches (u1), because the `lt` share scales with the extras; at 5828 extras it is free (-0.2%, `held_lt` -91.1%, s1). The 0.9% came from scoring `lt` candidates (w2), and `LT_EXTRAS_N=728` at 319 gives the 5828 cut (-90.6%, control -0.8%) at 25.7x matches (w1). Recounted on main at a scoring cap of 50 (f6, 2026-12-06): defaults cut `held_lt` 27.7% with the control -1.7% (better on 3 of 3 salts) at 1.54x matches; `LT_EXTRAS_N=728` cuts 90.6% with the control -4.0% at 22.5x matches (walk 28.5x, op 16.1x), so on salts 1-3 the control cost did not show and the work cost did not go away: the mine's scoring grows with the `lt` laws in rounds, scorings a round and laws a scoring alike, not through a few costly rules (y2), and taking several rules a round barely engages (z1: rounds -2.2%). On the redrawn `held_lt.txt` and m1's key (s1, 2026-12-06) the same arms read -31.8% with the control -0.3% at 1.54x matches, and -89.8% with the control -2.2% at 23.3x. On the staged table (c3, 2026-12-09) `LT_EXTRAS_N=728` cuts `held_lt` 90.6% (89.8% for the first-found table beside it) at 22.4x the matches of its own `lt`-on-top arm at the default extras in b3's gate (15.2x for the first-found table; a base with `lt` on, where the figures above are against `lt` off), so the cost has not gone away there. Timed under the CPU lease on salts 1 to 3 (f4 and h3, 2026-12-10, the b3 section's last two bullets): `LT_EXTRAS_N=728` on top takes 20.7x the job CPU (20.3x to 21.5x by salt) and 39.8x the matches of the default with `lt` off (4399 s against 212 s). Trigger: a goal-2 milestone that needs `lt` under `and`/`or`/`xor` in the mined rules, or a way to mine the `lt` laws at well under 26x the work (w1, 2026-11-27, met the cut and the control but not the cost; f6, 2026-12-06: still 22.5x matches on today's main). Evidence: `docs/tier-cycle/`, "`lt` rules mined for the staged table: level on `held_lt`, the control lead kept (b3, 2026-12-09)" (its c3 bullet), "`lt` on top recounted on today's main: the cost is still about 22x (f6, 2026-12-06)", "`lt` on top recounted on the redrawn `held_lt.txt`: 31.8% and 89.8% (s1, 2026-12-06)", "`lt` as a word pays on its own laws, counted only (the lt-word spike, 2026-11-20)", "`lt` as a word in the miner on main's base: `held_lt` M falls, the control rises (c1, 2026-11-26)" and "`lt` served on top of main's laws: the control still rises (j1, 2026-11-27)" (its n1 to y2 bullets). Status: parked.

- **Fold total-row guards** — what: drop the guard `choose(dom x y, .., z)` at Word sites whose domain is constant
  true (every row but `div` and `mod`), on both sides. Why parked: by decision (2026-11-13: every Word guard through the
  probe, the constant factor accepted, check up to 4x at `doubling(12)`). The four comparisons are guarded Word sites too since 2026-12-26 (they were unguarded bit
  rows; their domain is constant true): over the 40 census lines the check work is 0.98 to 1.065 of the old, median 1.01,
  and the build work 0.94 to 1.03, median 0.99 (`docs/runs/2026-12-26/cmp_value_spikes.txt`, GENERAL). Trigger: the gate's check time on
  Word-heavy programs matters (a budget or a JIT-latency target it misses), or the source reading wants a closed
  closure value as a plain literal instead of the built packing (the kernel converts the packing to the literal, but
  the walk needs the guards' branches on both sides: `docs/superpowers/specs/2026-11-13-closures-through-the-gate-design.md`,
  D1, run `2026-11-13-q2-literal-probe`). Evidence:
  `docs/superpowers/spikes/2026-11-13-fold-and-step-at-1-spike.patch`; `docs/tier-cycle/`, "Word-row guards through
  the probe: a spike (2026-11-13)" and "The gate's branch step made linear (2026-11-13)"; the cost table in
  `docs/tier-cycle/`, "The partial row and gcd through the gate (2026-11-13)", verified 2026-11-13. Status: parked.
- **Allocator bounds and the 32-bit allocation pointer** (v0.12 step 3) — what: `$alloc`'s claim (a block wholly inside a
  memory of at most 65535 pages, disjoint from every earlier block of the run, or a trap) is tested, not proved, and the
  abstract memory `Mem al nx ld st` has no bound, so the statement does not say a run fits. The wrap of the `i32` pointer
  and the dropped grow result are closed (2026-12-22). Why parked: a trap is no answer, and no target allocates near the
  limit (a synthetic loop does: "A tail loop never frees what it allocates", below). Trigger: a wrong value from a run
  that allocates near 65535 pages (none seen), or a spec that wants the statement to carry memory laws. Evidence:
  `docs/tier-cycle/`, "The applied entry (2026-12-21)", its bullet "The allocator tests the remaining space";
  `crates/tatic-wasm/src/print.rs#emit_allocator`; `docs/proven.md`, "What's actually proven, and what isn't", verified
  2026-12-22. Status: parked.
- **A tail loop never frees what it allocates** (2026-12-12) — what: compiled code bump-allocates a closure's
  environment (`crates/tatic/src/jit/lower_wat.rs#push_closure_env`, `crates/tatic-wasm/src/print.rs#emit_allocator`)
  and nothing frees it until the host zeroes the pointer before the next top-level call (`jit.rs#invoke`), so a
  tail loop that builds a capturing closure each iteration, one that escapes as a value, holds it until it returns
  (read from the code; only the curried loop was run), and the curried form of a
  call builds one record for each argument past the first. An installed module that runs out answers a trap and is
  not retried in the interpreter; the gate and the samples do not see it (a trap is no answer; the abstract
  memory has no bound, see the entry above). Options, by end state: keep closure calls flat (done where the reading can, by
  `docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`: a call the reading gives one argument
  at a time still builds a record for each argument past the first); release to a mark at a tail loop's back-edge when no argument can point above it (adds rows and replaces
  "each allocation is fresh" in the trusted model; the IR carries no types to decide it); rerun
  a memory trap in the interpreter (additive; the rows and the statement keep their meaning). Why parked: the only loops known to reach it are
  synthetic. Trigger: a census, test or mined term that traps in the JIT and finishes interpreted. Evidence: `docs/tier-cycle/`, "The fold step
  (2026-12-11)" (run `2026-12-12-c2-flat-call-worth-2`: a memory fault at the 4 GiB end, 200 million iterations),
  read 2026-12-12; that the interpreter stays bounded on that curried loop is from reading `lang/eval.rs`, not a run (a closure
  carried round the loop grows there too).
  Status: parked.
- **A `rec`'s self binder as a value** (k4, decision q1, 2026-11-16) — what: a nested `rec` whose body uses its self
  binder other than as a saturated call (passed as an argument, under- or over-applied, captured by an inner lambda)
  is declined by the compiler (`jit/compile.rs#build_read`: below `capture_base`) and runs interpreted. The shape that
  would cover it is an `ir::Read::SelfRef` that rebuilds the self word in a `Pointer` record from its own env word and
  table position; an unfold rewrite cannot stand in for it, and a top-level `rec` stays out of that read, since the entry
  has no table slot (`docs/tier-cycle/`, "A rec's self as a value, and a PAP as a value: two spikes"); an eta wrap
  that makes the entry's `rec` a nested one took 127 of 268 such terms on the spike's build (r3, 2026-12-20;
  `docs/tier-cycle/`, "The fold step (2026-12-11)"). Why parked: no
  census row needs it. Trigger: a census row or
  hot JIT term with such a nested self. Evidence: `crates/tatic/src/jit/compile.rs` (`build_read`), verified
  2026-11-16. Measured 2026-12-19 (e1, e2; run `2026-12-19-grouping-e1-arm3b`; `docs/tier-cycle/`, "The fold step
  (2026-12-11)", the sentences on what the declined terms end as): the trigger is not met. Every term whose reading
  stops at a nested own name comes from the untyped fuzz family t3, 13 of the 988 are well typed and 6 of those are
  `Accepted` rewritten; read with the own name as a closure of its own position (a reading only), 77 of 2691 entries
  are read with no cycle among their calls, two of them well-typed terms not `Accepted` today. On a typed draw of
  that family (f2, 2026-12-19, run `2026-12-19-grouping-g1-typed`, same section, the sentences on the typed draw):
  of 10318 distinct typed terms 141 well typed at their own count are declined at a nested own name and 57 at the
  entry's, and the seeded reading reads 43 of the 141 with no cycle; still fuzz terms only. On family t4, typed by
  construction (h3, run `2026-12-19-grouping-h1-typed`, same section, the sentences on what declines the 257): of
  17682 distinct terms (those not in the t3 draw run before it) 1031 well typed are declined at a nested own name and 299 at the entry's; the seeded reading
  reads 579 of the 1031 with no cycle, the name a plain value at the `Rec`'s own level in 307 of them, under an
  inner binder in 193, both in 66. None compiled: that is this entry's `Read::SelfRef`. With comparisons rare in
  that family (j2, run `2026-12-19-grouping-j2-t4-cmp2`) own names are the first cause of decline, 1204 of 18296
  terms, 487 of the 936 nested ones readable with no cycle. A design that needs no linked records and no new
  machine row is drafted in `docs/superpowers/specs/2026-12-19-self-ref-design.md` (j4), and a throwaway spike of
  it (k1, and its control k2) had 451 of those 487 `Accepted` and none `Rejected`, with no golden, census row or
  church-bv test changed. The pinned family
  (`crates/tatic/src/gate/tests/typed_family.rs`) counts the terms declined at such a name (`Outside(OwnName)`). Rerun on main, 2026-12-21 (same section, the
  sentences on today's main): of that family's 128 `OwnName` terms the spike has 44 `Accepted` and leaves 26, all with a root `Rec`; of those
  the entry wrap has 9 more `Accepted`, 8 staying `OwnName` as reported, none of them declining first at an own name
  once wrapped (g3). With the applied term as the source the spike has 1814 of the family `Accepted` against 1737
  without it, and a term that recurses through its name traps between 8000 and 10000 deep at wasmtime's default stack limit, where the interpreter answers
  (`docs/tier-cycle/`, "The applied entry (2026-12-21)"). Status: parked.
- **A `rec` with an empty parameter list and no lambda under it is not read** (f4, 2026-12-19) - what:
  `(rec f () body)` with a body that is not a lambda stops the gate's reading. Status: decided against: it is never
  well typed, so no reading could install it (none of the 820 such terms of run `2026-12-19-grouping-e1-arm3b`, and
  no reading of 20000 typed draws of the family that makes them met one, run `2026-12-19-grouping-g1-typed`;
  `docs/tier-cycle/`, "The fold step (2026-12-11)", the sentences on what the declined terms end as).
- **A once-used syntactic PAP of a literal `rec` as a value** (O5, decision o2, 2026-11-16) — what: let the βv
  specialiser and `verify/spec_check.rs` treat a once-used syntactic PAP of a literal `rec` as a value (spike n2,
  `docs/superpowers/spikes/2026-11-16-n2-pap-value-spike.patch`). Why: decided against (x1, 2026-11-18): it left a
  run-time PAP `NotCovered` and put validity in the specialiser; s3 expands every PAP in the `Rec` expansion instead, with a checked
  eta step (`docs/tier-cycle/`, "Partial applications as closures (s3, 2026-11-19)"), and both PAP rows are
  `Accepted`. Status: decided against.
- **The entry record's width against the fragment's arity** (v0.12 step 1) — what: `width_check` checks each record
  against its source term, but nothing checks the entry record's width and `EnvAccess` against `frag.arity`, the
  argument count the host calls it with. Why parked: not a regression, and a mismatch fails wasm validation or the
  host's argument-count check before anything runs (inference, not tested). Trigger: an entry that validates but
  mismatches its fragment's arity. Evidence: `crates/tatic/src/gate.rs#width_check`, verified 2026-11-16.
  Status: parked.
- **A module that is not valid wasm can be `Accepted`** (k2 control, 2026-12-19) — what: the gate's statement is about
  what a module computes and does not say the module validates. On the self-reference spike's build, with the own-name
  word built from local 1 in place of local 0 (mutant 2 of the k2 control), the gate `Accepted` 14 of the 451 terms
  though their modules are not valid wasm (4 seen refused by the engine, 10 by reading the WAT); in the two of the 14
  read by hand the function holding the word is never called, or the word is passed on and never used. No production
  lowering is known to emit such a module: it was seen only under a planted mutant. Why parked: the engine validates
  a module before it runs, so an invalid one is refused there and nothing wrong runs; the cost is a verdict that says
  `Accepted` for a module the engine will not take. Trigger: a use of the gate's verdict with no engine behind it (a
  verdict cached or exported, a second back end), or a production lowering found to emit an invalid module the gate
  accepts. Evidence: `docs/superpowers/specs/2026-12-19-self-ref-design.md`, "Spike (k1 and its control k2,
  2026-12-19)"; `docs/runs/2026-12-19/k2_mutants.tsv` (column `m2`);
  `docs/superpowers/spikes/2026-12-19-k2-self-ref-control.patch`. The mechanism and the engine's side (e3, 2026-12-23):
  the machine has no `i32` kind, so edits that are the identity on words pass (1609 of 5020 mutants from a fixed operator list), and the
  engine's refusal of such a module, an interpreter fallback no counter recorded, counts as a verification failure since
  5be622a9 (decision g1); `docs/tier-cycle/`, "The applied
  entry (2026-12-21)", the bullet "The gate accepts modules wasmtime refuses, and the engine never asks it about one",
  with two more options, not built. Status: parked.
- **Closures of more than one arity in one module** (decision e1, 2026-11-14; flat modules lifted 2026-12-03; per-site
  classes 2026-12-04; counts and per-site forms from the reading, S2, 2026-12-15) — what remains: the gate reads closure
  values and calls of several widths in one module (a closure
  call dispatches over its site's class, a table of the module's table list) only when its own reading of the source terms
  (`gate/reach.rs#closures`: a parameter count per lambda occurrence from the scan, a union-find over value slots, one
  class per call site by a fixpoint, a form per call site, `Reach::nested`; the one reading `compile::build` runs first)
  shows that no hop of a call reaches a closure of another width (`sites_agree`) and that no class holds a number and
  a closure (`kinds_agree`). Where it cannot show it, the verdict is `NotCovered`, and `compile::build`
  declines the same flows (the `Rec` expansion is then tried, which rewrites no lambda, so a term declined for its lambdas
  has no fallback since S3; before it the `I` curry was tried, `docs/tier-cycle/`, "The curried rows read as
  unary (s2, 2026-11-18)"). The marks refuse a closure used as a number before the type check sees it (the reading takes none of
  the four ill-typed crossed-width terms), but a number called and an over-applied closure are still the type check's to refuse.
  Why parked: (1) the check, like the nested reading, rests on `well_typed` running before the gate
  (`prove_install` takes the `verify/typing.rs#WellTyped` that only `well_typed` makes, decision w1): a call whose head
  is not a closure, or a nested site that over-applies a closure (`f 1 2` over a one-argument `f` that returns an
  `Int`), is no flow it tracks, so under `Fast` it traps past the table where the reading answers `z` on both sides (the
  gate alone accepts
  `((lam (f) (f 1 2)) (lam (a) (add a 1)))`; `gate/tests/gate.rs`,
  `an_ill_typed_unary_site_is_accepted_by_the_gate_and_declined_by_the_jit`); that type-safety argument is fuzzed, not
  proved (`verify/typing.rs`, `a_well_typed_term_never_goes_wrong`); (2) a class is a unification, so two closures a run
  keeps apart but the union-find joins stay one class, and a call whose class joins two widths is `NotCovered` (the terms
  still `call cycle` after stage 2, 0 at Task 5, are option e's trigger, below); (3) the compiler and the gate share one reading, so a
  bug in it, or in `classify` and `peel` (shared by the reading and the untrusted builder, as `parse` is), `free_indices` (the reading's
  captures alone, charged against the walk budget since 2026-12-14, and handed by position to the gate and the builder since S1, 2026-12-15, with `free_vars` its test oracle) (`jit/shape.rs`),
  is common to both and no second reading sees it (audited 2026-12-13, `docs/tier-cycle/`, "The fold step (2026-12-11)": no
  bug found, a `free_vars` fault fails closed, and a shared fault in the other two or in `match_self_call` is caught by
  `try_compile`'s translation validation or `ir::check`, not by the gate; the compiler's own flow pass and its differential tests went with D4,
  2026-12-04, with the one off-sample JIT-versus-`eval` run over the 38 shapes, `jit/flow_probe_tests.rs` (deleted in b64dbf3); restore it if a fuzz
  misses a width bug; the shapes' asserted answers in `gate/tests/gate_shapes.rs#SHAPES`, the mutant tests and the fuzz
  remain), and its walk is a tree walk charged per node (`WALK_STEPS`), so a very large term is `NotCovered`. Reading a
  mixed-arity module as `Rejected` was weighed and declined
  (decision n1, 2026-11-14: it moves goldens and buys no row). Trigger: a census row `NotCovered` for its widths,
  or a timing of nested calls on modules that install today. Evidence:
  `gate/tests/gate_reach.rs` (of the six ways a call reaches a closure of another width the two well typed are read and
  installed, the other four are `NotCovered`), verified 2026-12-15. Status: parked.
- **Capture lists past the oracle's 2000-node limit** - what: in a test build `gate/reach.rs#Slots::add` asserts each
  lambda's captures equal to `shape::free_vars`, but only while the reading's memo holds at most 2000 nodes (the oracle
  walks a body once per lambda, quadratic on a deep term); past it the captures the gate and the builder take
  (`Positions::caps`) rest on `free_indices`' own test and on code reading. Why parked: 18 of 67,251 positions in the
  probe and 9 of 175,898 in the census replay, with no finding on them. Trigger: a change to `free_indices`, or a
  wrong capture on a term of more than 2000 nodes. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", the
  paragraph on S1's landing (runs `2026-12-15-grouping-s1-probe`, `2026-12-15-grouping-s1-plain`), verified
  2026-12-15. Status: parked.
- **A capture looked up by position in its list** - what: `gate.rs#read_var`, `jit/compile.rs#build_read` and
  `gate/reach.rs#Slots::var` find a capture's slot with `caps.iter().position`, so a lambda that reads many distinct
  captures costs the square of its list's length, uncharged in the gate and the compiler. Why parked: unmeasured, and
  no census or hand term has a long list. Trigger: a term with hundreds of captures in one lambda, or a gate or
  compile time out of line with the steps charged. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", the
  s1 paragraph on cost (read from the code, not run), read 2026-12-15. Status: parked.
- **What the one-count rule still declines** - what: S3 (2026-12-16) lost 75 of 3312 typed template terms and 6 of
  3000 typed generated terms that had compiled through the `I` curry: a class that holds closures of two counts
  is refused. With the scan's one-count rule (2026-12-17) all 75 compile (`Accepted`, installed; 27 of them through their expansion). Still declined:
  (1) the 6 generated terms (`docs/runs/2026-12-17/p4-six-terms.tsv`): each stops as written in the walk at a call without a shape
  (likely a `Rec` called short of its chain), and its expansion stopped at the per-hop check. Since the scan says
  one to the result of a known lambda called short of its chain (t1, 2026-12-17), 5 of them are read through
  their expansion: 2 are installed, 2 are `NotCovered` at the work cap (the entry "A gate budget of 2^25") and 1,
  `m1gen-1-943`, because its module's calls form a cycle (through a lambda of one parameter, not a `rec`: closures
  that call each other through a class, so not the trigger of the entry "Real recursion stays cyclic under every
  class"). The sixth, `m1gen-2-86`, is still declined: a hop of two arguments meets a class of one closure counted
  at one and two counted at two. Prototypes (v2, 2026-12-18): making the one travel along a pass-on (nodes unified,
  or forward from a node that holds a closure) does not read it; rereading with the failing class's nodes lowered
  to one does, and the gate then leaves it `NotCovered` at the work cap, so no arm installs it. That retry also
  subsumes the one-binder and short-call rules on every corpus measured (same categories with them off), at 2380
  rereads against 288, and moves nothing else but 87 m1 templates from unread to read as written (verdicts the
  same). Not built, by decision (w1, 2026-12-18): no corpus term gains an install from any arm. Since (x2 to x4,
  2026-12-18): the lambda of one binder in that class is read under no use node (it is the argument left over at the entry body's over-applied `let`, y2), so no flow between nodes can
  reach it; a reading the retry does not rescue pays at most one reread with the scan (about 3500 of them a sweep) and up to three without (y3); the same retry with no scan at all keeps every category (one g1 template's row goes from grouped to nested, 3.3
  times the rereads of the retry with the scan and the two rules off); and with the retry `m1gen-2-86` would be `Accepted` at 2438662 work, 1.16 times the cap; (2) one template, `eta-expanded-param/rec-flat/rec-flat` (not one of the 75), left declined by decision
  (o1, 2026-12-17): it hands one `Rec` bare beside its own eta wrapper, and `expand_recs` refuses a base that holds the
  expansion's redex (`jit/compile/tests.rs#a_rec_handed_bare_beside_its_own_eta_wrapper_is_declined`). Why parked: no
  census, corpus, shape or hand row is among them. Trigger: a census or corpus term declined for a class of two
  counts. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", the paragraphs on the entry gates before S3, on
  the one-count rule and on the built rule on the corpora (runs `2026-12-17-grouping-p2-built`, `-p2-rec1`,
  `-p3-occ`, `-p4-six2`, `-p4-expanded`, `-s2-built2`, `-s3-less`, `-t1-built`), 2026-12-17, and the paragraph on
  the three prototypes (runs `2026-12-18-grouping-v2-screen`, `-v2-arm3`, `-v2-arm4`, `-v2-hand`, `-x2-unify-trace`, `-x3-arm5`, `-x4-budgets`, `-y2-born`, `-y3-arm3`, `-y3-arm4`, `-a2-arm3`, `-a2-arm4`, `-a2-arm5`, `-a3-reading-tests`, `-b2-arm3`, `-b2-arm4`, `-b2-arm5`, `2026-12-19-grouping-c2-arm3`, `2026-12-19-grouping-c2-arm5`, `2026-12-19-grouping-e1-arm3`, `2026-12-19-grouping-e1-arm3b`), 2026-12-18. Status: parked.
- **A literal `Rec` called short of its chain has no shape** - what: `jit/shape.rs#classify` gives `Shape::OtherCall`
  to a `Rec` head given fewer arguments than its chain (`((rec r (i b) ..) 2)`), and the walk of the reading stops
  there, so the term is unread as written. Why parked: no term is lost to it alone: of the 499 m1 templates with
  that variant that stop in the walk (named `OtherCall` for 15 of them, the rest unnamed), 484 are installed
  rewritten and those 15 were declined until the one-count rule and compile rewritten since (the entry above; that the rule reads
  their expansion is an inference). A shape for it means a run-time partial
  application of a `Rec`, decided against in favour of the checked expansion ("A once-used syntactic PAP of a literal
  `rec` as a value", above). Trigger: a census or corpus term declined
  with this as its only stop (kept by decision l1, 2026-12-17). Measured 2026-12-19 (e1; run
  `2026-12-19-grouping-e1-arm3b`, same sentences of the fold step's section): not met. Of the 702 terms whose own reading stops there 426 are
  well typed, and 421 of those `Accepted` rewritten; the other five of the 426 are four terms `NotCovered` after their expansion compiles
  (three over the budget, one on a cycle) and one fuzz term whose expansion stops at an own name. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", the
  paragraph on the 27 and the 24 (runs `2026-12-16-grouping-j-probe`, `-j-probe2`), 2026-12-16. Status: decided against.
- **A lambda handed to a let-bound function reads one parameter** - what: the scan (`gate/reach/scan.rs#scan`)
  counts a lambda's parameters from its uses, and an argument of a head it does not know reads one; a variable bound
  by a `let` to a literal lambda is such a head, so `(f u)` with `u` a lambda of two binders makes `u` a function of
  one parameter that returns a lambda, and its call nests: two dispatches and a heap-allocated partial application
  where the module was flat (one dispatch, no memory) before S2. Four hand rows of the probe's direct route moved
  (`h5-pass-through-and-hand-back` twice, `v4-diamond-higher-order`, `v4b-diamond-passes-on`), all still installed and
  equal to `eval`; no census row moved on either route (through the pipeline the specialiser inlines such a `let`; on
  the direct route every module that was flat keeps its text, the cause not looked into). Why parked: by
  decision (a1, 2026-12-15): no pipeline or census row pays, and following a let-bound head adds a binder kind to
  trusted code whose use nodes are keyed by the lambda's hash. Trigger: a pipeline or census row that loses a flat
  call this way, or a timing of higher-order code compiled without the specialiser. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)",
  the paragraph on S2's landing (runs `2026-12-15-grouping-b0-probe2`, `2026-12-15-grouping-s2-probe`; the cause read
  from the scan's rules and one module text, not traced), verified 2026-12-15. Status: parked.
- **Use nodes keyed by the lambda's hash** - what: the scan keeps one use node per parameter and result of a lambda,
  keyed by the lambda's hash (`gate/reach/scan.rs#UseCounts`), so two occurrences of one lambda share their counts and a
  use of either lowers both. Why parked: precision only (a shared count is the meet of both occurrences' uses, and the
  per-hop check refuses a wrong width whatever the count), and no census or hand row was seen to lose a flat call by
  it; since the one-count rule (2026-12-17) a hand term does, pinned by
  `gate/reach/tests.rs#a_lambda_of_one_binder_lowers_an_equal_heads_other_occurrence`: a head lambda written twice,
  handed a lambda of two binders at one occurrence and of one binder at the other, calls both nested. Counted with a scan keyed by occurrence (2026-12-17): a closure would be read at another count in 0 of 1803 census
  terms, 0 of 1079 h2 templates, 20 of 3312 m1 templates (all 20 install rewritten today), 2 of 2141 generated terms, and in
  all 6 generated terms S3 lost (the entry "What the one-count rule still declines"); occurrence keys
  did not get them read: with every lambda occurrence made textually unique by a value-keeping tag (no lambda is then
  met at two occurrences), each stops in the reading where it did, as written and in both expansions (run
  `2026-12-17-grouping-r1-tagged2`). A build has two costs the count does not show: the
  scan cannot use the walk's positions (they depend on its counts), so it needs its own occurrence table the walk
  follows, and the node count is then bounded by scan steps, not by the store, so node creation must be charged.
  Trigger: a census or corpus term that nests a call, or is declined, because an equal lambda elsewhere is used
  otherwise. Evidence: the spec's Design, pass 1
  (`docs/superpowers/specs/2026-12-12-binder-grouping-in-the-reading-design.md`), read 2026-12-15; `docs/tier-cycle/`,
  "The fold step (2026-12-11)", the paragraph on the built rule on the corpora (run `2026-12-17-grouping-p3-occ`).
  Status: parked.
- **The marks' over-refusals** - what: `kinds_agree` refuses a class that holds
  a number and a closure even when the mix sits behind a dead branch (an `if` on a constant condition with a number on
  one arm and a closure on the other: 5 census terms on the direct route, all installed through the pipeline). Why parked: the
  refusals are what keeps a closure out of an operand without the type check, and the reading does not evaluate
  conditions. Trigger: a census row through the pipeline that the marks
  keep from compiling as written. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", the
  paragraph on S2's landing (the 5 ids; run `2026-12-15-grouping-mutants`), verified 2026-12-15. Status: parked.
  (The walk's decline of a `Rec` value, once the other half of this entry, was removed 2026-12-16: same finding, the
  paragraph on the `Rec` decline.)
- **A self call in the entry is untested in the scan** - what: the walk's `SelfCall` arm reads the owner's parameter
  counts by its position's hash, and the entry has no position, so a self call of a `Rec` entry reads count one for
  each argument; no test hands a lambda of two binders to an entry's self call. Why parked: the entry's parameters are
  numbers (the engine calls it on `Int`s, and the marks refuse a closure there), so such a term is refused anyway;
  untested, not known wrong. Trigger: an entry that may take a closure, or a change to the `SelfCall` arm. Evidence:
  `gate/reach.rs#Slots::walk` (the `SelfCall` arm's comment), read 2026-12-15. Status: parked.
- **Rerun the untyped fuzz and the oracle on a change to `shape.rs`** - what: the reading and the builder share
  `jit/shape.rs` (`classify`, `peel`, `peel_at`, `match_self_call`, `free_indices`), and what shows they are right is
  runs, not a guard: the three-reference differential, the untyped `Rec` fuzz through the engine and the containment
  oracle on the census. Of these only a seeded slice of the fuzz (`gate/tests/untyped_slice.rs`) and the oracle's
  hand cases run in the suite. Why parked: the full runs take minutes to hours and their harnesses are throwaway
  patches (`docs/runs/2026-12-29/patches/untyped-fuzz-and-shape-differential.patch`, which applies at 5005d3ae; those of 2026-12-13 and 2026-12-14 no longer apply), and the census oracle needs its stored-hash assertion dropped (above, "Dated census files no longer replay"). Trigger: any change to `jit/shape.rs` or
  to the walk's reading of a `Shape`. Rerun 2026-12-29 after v0.16's change (a comparison as a value, `if` on any word; the fuzz now draws both, not the six new operators): the differential 0 mismatches on 522,444 subterms (`2026-12-29-u2-q3-differential`), the fuzz 0 disagreements with the marks on in 60,000 terms of seeds 21 to 23 (`2026-12-29-u2-t3-fuzz-full`), the oracle 0 violations in 12,678,962 closure calls, counts as on 2026-12-15 (`2026-12-29-u2-oracle-census-rehashed`). Evidence: those runs, and `2026-12-15-grouping-u1-q3` and `2026-12-15-grouping-s2-oracle`,
  verified 2026-12-29. Status: parked.
- **Refusing a call whose head is a number** - decided against (2026-12-13): the reading leaves a call on a class with
  a number and no lambda to the empty table's trap; refusing it moved no probe row, failed 20 more tests and bought no
  soundness. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", block "The number marks audited, ...". Status: decided against.
- **Peel's uncharged work on a shared long chain** - what: `jit/shape.rs#peel` (and `classify`'s peel of a call's
  root) counts a lambda's whole chain of binders once per occurrence of the lambda, uncharged against the walk budget
  (the scan peels it again, `gate/reach/scan.rs#scan_lambda`, so an occurrence is peeled more than once; `peel_at`'s
  walk of its `count` binders is not in `PEEL_STEPS`, the test's counter);
  a closed chain of k binders doubled n times through `(add t t)` is looked at 2^n times (figures in the fold-step doc's paragraph of 2026-12-14 on the memo), so the cost is k times the occurrences, bounded only by `WALK_STEPS` times k. Why
  parked: a different mechanism from the free-index walk (it needs `peel` charged or memoized by hash, a design
  choice), found while landing the memo, with no census or hand term near it. Trigger: a term with a long binder chain
  used many times (a wide function's long lambda chain), a gate or compile time out of line with the steps charged, or the
  decision to charge `peel`. Evidence: `docs/tier-cycle/`, "The fold step (2026-12-11)", the paragraph of 2026-12-14 on the
  memo that landed (runs counted directly, not recorded; the verifier did not rerun them), read
  2026-12-14. Status: parked.
- **Curried dispatch whenever closures may differ in arity** (decision g1, 2026-11-14) — the JIT kept `Fast` dispatch
  with its arity trap; s2 (2026-11-18) deleted curried dispatch altogether, and such a module is now declined or
  curried in the source. Status: decided against.
- **A bit-trie for `table`'s static calls** - decided against (decision h3, by j2's count, 2026-11-15): in the 31
  `Accepted` census rows a static call reduces one `eq_bv` test at most, the chain's first, which a trie over 64 bits
  would test bit by bit all the same (`docs/tier-cycle/`, "Unary closure calls nested (2026-11-14)", the `table`
  sub-bullet). Status: decided against.
- **Comparing fewer bits in `table`** - what: `machine/statement.rs#table` compares a static `Call`'s 64-bit index
  with each position in full (about 5200 work a test); the shape check already refuses a `Call` to a position outside
  the module (`machine.rs#shape_check`, through `shape`), so a comparison of the low `ceil(log2(width))` bits would pick the same
  callee for every code the gate reads. Saves the chain's share of gate work: median 2.1%, at most 16.5% of a census
  row's (j2, same sub-bullet). Why parked: a change to the trusted statement for a small, bounded saving. Trigger: a
  real module with many static callees, or gate work becoming the JIT path's cost. Evidence: same sub-bullet and
  `docs/runs/2026-11-15/j2-table-chain.tsv`, verified 2026-11-15. Status: parked.
- **A source-only gate budget** - the work cap counts the machine side too, so padded code can turn a `Rejected` into
  `NotCovered`, which is not installed (before stage 3 a second prover then decided it); a budget read from the source alone (the deleted `cost` and its
  `CALL_WEIGHT`) erred both ways by up to 3.5 times the anchor's work (same section). Status: decided against
  (decision e1, 2026-11-15).
- **The statement and the proof share one `Ctxt`** - what: `machine/statement.rs#statement` and `machine/sim.rs#prove` each
  build the same pieces of every position once (the proof's `Head` has its own `Ctxt`, at the head telescope's
  depth), so the pieces are built twice a gate run; the statement sharing the proof's scope is about 12% of gate
  build by estimate (item TH3 of `docs/superpowers/plans/2026-12-12-gate-build-cleanup.md`, not run). Why parked:
  the statement is trusted, and one scope for both moves the trust boundary: it needs its own decision. Trigger:
  gate work becoming the JIT path's cost, or a hot over-budget term (stage 3 already sends over-budget terms to the
  interpreter). Evidence: the same item; the per-`proof_open` rebuilds (26.2% of gate work on modules of 40
  positions or more, `docs/tier-cycle/`, "What gate work is made of once lambdas are unshared (g4, 2026-12-04)") are
  gone since 2026-12-12. Status: parked.
- **One position per lambda and class** - what: occurrences of a lambda with the same callees at every site share a
  position. Measured: work 0.78 times on the 103 terms over 2^23 (40 then fit in 2^23, 98 in 2^24), 0.966 on the 1058,
  every `Accepted` term kept. Why parked: the gate's reading run on the merged module merges contexts and reads it
  cyclic, so the classes must come from the unshared reading through a checked merge, or from a reading that keeps
  contexts apart; no mutant was run. Trigger: the over-budget residue still mattering after p1's per-piece handler (built, spec D1a; Task 5's replays measure it).
  Evidence: same section. Status: parked.
- **A gate budget of 2^25** - what: `gate.rs#MAX_GATE_WORK` is 2^21; 12 sampled of the 103 terms over 2^23 are
  `Accepted` within 2^25 (8.5 M to 24.3 M work) and the fit puts all 103 there. Why parked: up to 250 s a term on a
  busy machine, and every term that still does not fit costs 16 times longer to decline. All 183 stage-3 residue terms (over 2^21, now interpreted) fit 2^23 (run `2026-12-04-cc-s2-replay23-2`). Timed on 2026-12-06 (run `2026-12-06-f3-over183-timed3`, one thread, machine at 52% load, so the times are upper readings; patch `docs/superpowers/spikes/2026-12-06-replay-time-column.patch`): the 183 take 266 s of gate time for 615 M work (0.43 us a unit), a term 0.65 to 4.77 s (median 1.29 s, 90th percentile 2.16 s; 32 under 1 s, 155 under 2 s), compile time at most 20 ms, peak commit 745 MB. So a cap of 2^23 would block a first call for up to about 5 s, against about 0.9 s at 2^21 at the same rate. Decided 2026-12-06 (l1): the cap stays at 2^21 and the residue stays interpreted; kept again 2026-12-18 (z1), with the three generated terms below in view. Trigger: a hot over-budget term in a real workload (none known: 180 of the 183 come from one fuzz test, 3 from stress tests). Three generated terms of the grouping work are over the cap too (2026-12-18, run `2026-12-18-grouping-x4-budgets`): `m1gen-2-208` fits 2^23 (4263842), `m1gen-1-374` fits 2^25 (11846131), and `m1gen-2-86`, which only a prototype reads, would fit 2^23 (2438662); none is a workload term. Evidence: same section, and that run; `docs/tier-cycle/`, "The fold step (2026-12-11)", the x4 paragraph. Status: parked.
- **A hotness-tiered re-gate for over-budget terms** - what: a budget-`NotCovered` term retried after N interpreted calls at a larger budget, off the caller's thread, so a cold term never pays for the larger budget and a hot one gets compiled. Why parked: it adds a cache state (over budget, retry pending) and a thread, so it needs its own plan. Trigger: a hot over-budget term in a real workload (none known: 180 of the 183 come from one fuzz test); the timed verdict on 2^23 (0.65 to 4.77 s a term, see "A gate budget of 2^25" above) was by decision l1 (2026-12-06) not enough on its own; offered again as the way to have no one cap and parked again 2026-12-18 (z3), the trigger still unmet. Evidence: run `2026-12-04-cc-s2-replay23-2` (all 183 residue terms `Accepted` at 2^23), verified 2026-12-05. Status: parked.
- **A work estimate from the position count** - what: decline before building the statement when 25,985 + 19,660 p +
  256.2 p^2 (p positions) exceeds the cap; it predicted 12 held-out terms within 7%. Unlike "A source-only gate budget"
  above it counts positions after the reading, and it changes no verdict. Why parked: fitted on one census; saves only
  the work of terms that end `NotCovered` anyway. Trigger: budget-declined terms becoming a measurable share of JIT
  time. Evidence: same section. Status: parked.
- **A distinct `i32` kind** — why parked: no v0.8 target holds an `i32` value; v0.8 removes the env word from covered
  callees (`docs/superpowers/specs/2026-11-10-v08-recursion-once-design.md`, D3). Trigger: the first `i32` arithmetic in a gate target. Evidence: same spec, "Departures from the
  decision file", verified 2026-11-11. Status: parked.
- **Renaming `tatic-wasm`** (the crate holds the backend-independent machine after v0.8) — why parked: a rename has no
  consumer yet. Trigger: a second real backend. Evidence: `docs/superpowers/specs/2026-11-10-v08-recursion-once-design.md`, "End-state fit", verified 2026-11-11. Status: parked.
- **Mined rules as kernel conversion rules (q2)** — what: admit a mined rule as a conversion rule of the kernel
  (Dedukti's shape), with checks for typing preservation and confluence, so `refl` closes what the rule rewrites. Why
  parked: a rule is justified only for canonical words (every promoted rule is proved through the `GoodBv` guard, and
  the kernel has no eta), so admitting it at a neutral word assumes what the kernel cannot prove; removing the guard
  needs native `Bool` and `Bv` with eta or projections. A rule also needs a head to match, and beta erases it: the
  normal form of every left side tried is one bit circuit stuck on `x`'s eliminator, with no operator left in it, so a
  rule must match a bodiless operator constant (a theorem-table entry tied to its circuit by a bridge theorem) before
  normalisation; a higher-order pattern does not avoid it (x3), and 17 of the 54 shipped rules need no rule at all,
  since `Refl` proves them (x1). Width is not a blocker: every shipped rule proves at width 64. Trigger: a consumer
  that needs an equation the kernel cannot derive by proof. Evidence:
  `docs/decisions/2026-11-30-a-more-novel-kernel.md`,
  "What blocks q2: the guard, not the width (t2, 2026-11-30)",
  "Matching under beta (v2, 2026-11-30)",
  "Rules that hold by conversion (x1, 2026-11-30)" and
  "A higher-order matcher (x3, survey, 2026-11-30)", verified 2026-11-30. Status: parked.
- **An equational sequent core, `Θ ; Δ ⊢ s = t`** — what: a kernel whose judgment is an equation under declared
  datatypes and assumed equations, with congruence, case split and induction as rules. Why parked: by decision
  (j1, 2026-12-06) after the paper check: it can state the all-fuel simulation and a width-free `x & x = x`, but only
  once completed with eight filled gaps, one of them a trusted structural-recursion check, and its edge (built-in
  congruence, no `GoodBv` guard) is also offered by a native `Bool` and `Bv`, which is cheaper. The graded sequent,
  `Δ ⊢ e : A @ r`, is decided against: no grade is consumed in either statement. Trigger: a prototype of a kernel with
  native `Nat`, `Bool` and `Bv` to compare proof cost against, or a statement the current kernel cannot make that this
  one can. Evidence: `docs/decisions/2026-12-06-sequent-paper-check.md`, verified 2026-12-06. Status: parked (the
  graded design: decided against).
- **A statement digest as the lemma cache's key (w3)** — what: key `lemma_cache`'s file by blake3 over a statement's
  `bin::write` bytes, not by the builder's request key, so entries could be shared across builds and merged from
  concurrent writers (a degenerate content-addressed table; positions stay inside a job). Why parked: no consumer: loops
  share `lemmas.bin` in turn and sweeps keep one file per lane; a digest is a checksum, not evidence, and church-bv
  would gain a dependency. Additive to the table, so nothing has to change first. Trigger: a library of lemmas shared
  across builds or written by concurrent processes. Evidence: `docs/decisions/2026-11-30-a-more-novel-kernel.md`, "u1
  against u3: positions or content hashes (2026-11-30)", verified 2026-11-30. Status: parked (by decision, w3).
- **Real recursion stays cyclic under every class** — what: a closure that calls itself through a `rec` keeps a class
  edge to itself, so `call_cycle` declines it however narrow the class; the class reading does not make recursion
  acyclic. Why parked: out of scope of the callee classes (spec, "Out of scope": capturing real recursion as a
  cycle-free class); the 746 census terms are acyclic by class, so nothing is waiting. Trigger: a census term declined
  for a cycle whose source is a `rec`. Evidence: `docs/superpowers/specs/2026-12-03-callee-certificate-design.md`,
  "Parks (same commit as stage 1)" under "End-state fit", verified 2026-12-04. Status: parked.
- **The conditional second build (D2)** — what: build with shared positions first and unshare only when the shared
  module has a class cycle, so a module without one keeps its smaller wasm and cheaper gate work. Why parked: always
  unsharing is one mechanism and removes the pre-check; stage 0 measured 1.15 times the positions and 1.027 times the
  gate work on the 1058. Trigger: unsharing exceeds Task 5's bound on the 1058 (median wasm bytes and gate work at 2^21
  within 1.2 times the base). Evidence: `docs/superpowers/plans/2026-12-03-callee-classes.md`, "Task 5: Stage-2 end";
  spec D2, verified 2026-12-04. Measured: gate work median ratio 0.992 and wasm bytes median 1.000 over the 1058 at 2^21,
  inside the 1.2 bound (the callee-certificate spec, "Stage 2 result"), verified 2026-12-06. Status: parked (trigger not fired).
- **Option b, a containment lemma per site** — what: a kernel-checked lemma per call site that the callee lies in the
  class, in place of the gate's reading. Why parked: no flow invariant is sketched, and 183 terms already exceed the
  work budget 2^21. Trigger: `well_typed` proved (F3 then no longer rests on a fuzz). Evidence: the spec's "Options for
  where F2 (and F1) come from", "a, b, d (rejected)", verified 2026-12-04. Status: parked (by decision, 2026-12-03).
- **Option e, class checked by running** — what: accept a class the compiler guessed and let the engine answer a
  class-miss trap by the interpreter (`JitEngine::apply` contract moves to "a value agrees; a class-miss trap reruns").
  Why parked: with f's reach at 746 of 746 it has no terms left to win, and it weakens `apply`'s contract. Trigger:
  terms f's unification cannot separate (still `call cycle` after stage 2): 0 at stage 2 (`cc_compare.py`, 2026-12-04), so the trigger has not fired. Evidence: the spec's
  "Options for where F2 (and F1) come from", option e, and "Decision", verified 2026-12-04; 0 call-cycle terms remain (the spec's "Stage 2 result": none still call cycle of 746), verified 2026-12-06. Status: decided against.

## Kernel memos, footprint and allocation

- **Whether large OS pages stay on by default (the time half of the A/B)** — what: time `proof-cost-split` and the `church_bv` test exe with large pages on and off, then decide the default in `.cargo/config.toml`. Why parked: by decision 2026-11-07, back to research; counts are done and the timed run needs a quiet machine. Trigger: a slow or unrepeatable first run blamed on the allocator, a count A/B that large pages blur, or a quiet machine with nothing better queued. Evidence: `docs/tier-cycle/`, "Why a retired-instruction count wanders" (its last bullet, 2026-11-07); scripts and inputs in `docs/runs/2026-11-07/` (`m2build.sh` leaves the `tb.exe` copy to be done by hand; `m2time.ps1` is unrun; launch it with `run.ps1 -Timed -Affinity 100 -HoldMin 20`). One timed data point since: on the gate's check large pages save 4-7% at d = 12-13 (doc 15, "Testing the survey's options (2026-11-09)"). Status: parked.
- **Kernel memo, walk and arena levers: each within noise or worth about 1-3.5%** — what: the levers left from the
  kernel speed-up and id-arena work, each measured or bounded small. Why parked: none is worth its code or its trusted
  surface at its size. Trigger: a profile of the kernel check showing the cost the lever removes (each item's own
  trigger, where it has one); the kernel check was 4.4% of a streams sweep's busy samples (run
  `2026-10-26-cu14-base-prof`). Evidence: the section each item quotes. Status: per item.
  (a) *Shared node id with an immediate leaf value, and per-table height cutoffs*: leaf cutoffs for the infer, shift
  and instantiation memos within noise (82.2 against 81.6 s; "Leaves skip the infer and shift memos (negative,
  2026-10-13)"). Decided against.
  (b) *Low-node cutoff for the other memos*: removes 3% of `shifts` entries and under 1% of the others, which hit 81-83%
  against 43% overall ("Memo census of rule 33's check"). Decided against.
  (c) *Closed-term normal-form cache across calls*: at most about 70 ms of 6.76 s (1%), and it adds to the trusted
  kernel ("A closed-term normal-form cache would save about 1% (negative, 2026-10-13)"). Decided against.
  (d) *Skip `inst_get` for argument-list ids with no entry yet*: at most about 1.4% of busy samples, too small for the
  per-id flag it needs ("Who looks up what, and how much a one-entry slot per node would catch"). Parked.
  (e) *`uses` before `inst_get` in `inst_rec`'s `go`*: never A/B'd in this order; at most 1-2%, and a swap may lose,
  since a one-entry slot answers 82% of `uses` lookups ("Survey: the lever after the trace filter"). Parked (not
  built).
  (f) *Canonical handles end to end* (a builder-interface change across `crates/church-bv`): at most about 3.5%, less in
  practice ("How many builder inputs the caller already holds"). Parked.
  (g) *Walk or memo chosen by term size*: a size threshold, not a general mechanism; the slot's misses alone cost +5% on
  small terms ("The shared memo in the real kernel: negative"). Parked (not tried).
  (h) *Smaller bytes per node* (merged memos, dropping the stored hash): the maps hold about 30 B used and 54 B
  allocated per node, and the cheap levers are worth about 3% ("The hash maps' load and entry size"). Parked.
  (i) *Reserved or presized arena storage, and scattered table growth* (`reserve_rehash`, `Space::push` 2.1%):
  presizing, 4x growth and fixed arrays were neutral, growth is below the benchmark noise of about ±5%, and whether 2%
  is worth having is open ("Arrays that never grow"; "Survey: where the growth comes from"). Trigger: a profile shows
  growth (`reserve_rehash`, `memcpy` from `Vec` growth) as a visible share of the build. Parked. Retested on the gate's
  check, where growth is about half the first check's 16 MB read misses: a first check and a repeat with the capacity
  kept differed, paired, by +4.7 ± 5.0 ms of about 490 at d = 13 and -0.8 ± 2.0 of 113 at d = 11 (untimed; doc 15,
  "Where the excess goes, profiled (2026-11-09)"), so presizing is worth at most about 3% there and a miss share alone
  no longer meets the trigger; a timed A/B must. Counted in `join_search` (2026-12-03, `docs/superpowers/plans/2026-12-02-cleanup.md`,
  "TP3"): one arena of its tables per job, kept between searches, is -1.5% of a cold loop's retired instructions (best -2.0%), so
  growth there was a visible share by count.
  (j) *The id arena's own parked items*: raw-`Ref` walks for `inst_rec`, `uses`, `conv_whnf`; a bitset for
  `hc::exceeds`; variable-length (12 B) nodes; in-process collection of the persistent space; a shared frozen
  persistent space; compiled code reading ids. The profile at 3407 shows no `resolve` ("Id arena Stage 3";
  `docs/superpowers/specs/2026-10-14-id-arena-spec.md`, "Parked", and the "Parked:" notes under "Stages"). Trigger:
  "if a profile shows `resolve`" (raw `Ref` walks); "if its walk shows" (the bitset). Parked.
  (k) *A quiet-machine rerun of the knee in ns per node against n*: best-of-4 under load had non-monotone steps larger
  than the knee ("ns per node against n after shared-only walk memos"). Trigger: the other sessions' jobs are gone.
  Parked.
- **One head beta before `whnf` in conversion** — what: in `def_eq`, before `whnf`, contract one syntactic head
  beta on a side and compare by pointer with the other (patch `docs/runs/2026-11-12/patches/head-beta-on-memo-probe.patch`).
  Why parked: by decision 2026-11-12; on top of the merged instantiation memo it saves 0-8% of check work
  (`capturing_closure_loop` -7.7%, `held_out_b` -3.7%, `straight_line` -1.2%, doubling about 0), it is a special case
  in conversion, and it breaks `whnf_memo_outlives_one_def_eq_in_a_scope` (no `whnf` entry is written). Safe on
  rejections: a failed attempt costs at most one contraction per side. Trigger: a program whose check is dominated
  by conversion of a beta redex against its contractum, with the memo on. Evidence: `docs/tier-cycle/`, "The proved
  loop form: measurements" (its head-beta and depth-4 telescope bullets). Status: parked.
- **One persisted-proof memo helper for `CLOSED` and the job's `tree_laws`** — why: both keep `(PExpr, PExpr)` made by `tatic_kernel::persist` and read back with `.get()`, by hand in two places; a helper beside `gen_memo` would hold that once. Code hygiene only, no speed in it; the other memos don't fit (`RewriteMemo`'s maps are carried across rule sets by trace, `OP_CACHE` is interning, the config-keyed statics are unrelated). Trigger: a third persisted-proof memo, or either one changing. Evidence: `CLOSED` in `crates/church-bv/src/rewrite/plan.rs`, `job.lemmas.tree_laws` in `machine.rs` (its `Lemmas` field in `job.rs`), `gen_memo` in `encoding/gates.rs` (2026-10-19 memo survey; symbols re-verified 2026-10-27). Status: parked.
- **Cache the built class table** — why: each process builds the table from the key file in about 0.6 s (1.5 s before 08adb24), once per long-lived worker; a cache file adds invalidation and format work for that. Trigger: the build exceeds a few percent of a worker's lifetime. The staged build took 2.8 times the first-found one in the gate's processes (median 6319 ms against 2269 ms, loaded machine, run `2026-12-08-stg-gate-ab`); since its stages share the classes' values it retires 12% fewer instructions than the first-found build and ran 9% longer, untimed (`docs/tier-cycle/`, "The staged build shares the classes' values between its stages: fewer instructions than the first-found build (a2, 2026-12-09)"). Under a sweep an arm's 9 builds are 2.8% of its job CPU (6.9 s of 247 s; 4.9% before the cut), so the trigger has not fired. The driver's higher `peakproc` beside the cut (up to 4130 MB against 3074 MB, run `2026-12-09-b2-build-gate`) is its stream generation's on four threads (since e1, 2026-12-10, that build peaks at 1569 MB where it read 2849 to 3617 MB: `docs/tier-cycle/`, "The streams' value classes in sweeps over slices of the inputs: the driver's four-thread stream build peaks at 1569 MB where the memo read 2849 to 3617 MB, at the memo's time (e1, 2026-12-10)"), not the build's own commit (9 to 96 MB higher in the driver): the tip made to intern every candidate again peaks 0.9 GB lower on four threads and level with the tip on one (1533 MB against 1521 MB), where 552c2c14 reads 1579 MB against the tip's 1527 MB (same section, c2). Evidence: `docs/tier-cycle/` ("A key refined by counterexamples"); `docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md`, decision 1 (2026-10-22). Status: parked.
- **Large `check_in` segments that commit only what they touch** — what: on Windows stacker's `CreateFiber(size)` commits the whole 64 MB `CHECK_SEGMENT`, about 150 MB of a sweep worker's 446-490 MB peak commit with two or three running at once; a fiber of our own (`CreateFiberEx`, small commit, 64 MB reserve) would drop it without the boundary crossings a smaller segment brings back. Since cbcc4c1 a thread with 64 MiB of stack room takes no segment (`CHECK_STACK`, 256 MB reserved: church-bv's entry thread and, since 2026-11-09, the sweep worker's task threads and lanes), so what remains is threads on smaller stacks (a test's, an embedder's); that cut a salt-1 sweep's job peak commit by 36-47 MB of 4.5 GB and left its largest process at 3336 MB (`docs/tier-cycle/`, "After the per-call memo, the inst gate and the write misses"; run `2026-11-09-q1-stack-commit`). Why parked: commit charge only, no RAM (peak working set 221-304 MB), and two lanes peak at about 1.15 GB of commit. Trigger: commit charge becomes a limit (a commit-limit failure, or more lanes or threads per worker). Evidence: `docs/tier-cycle/` ("What the rest of that peak is", 2026-10-23); `crates/tatic-kernel/src/stack.rs` `CHECK_SEGMENT`; rechecked 2026-11-06 on stacker 0.1.25 (`2026-11-06-j3-fiber-commit`), where process commit rose 65664 KB inside a 64 MB segment and the whole allocation was one committed region. Status: parked.
- **Winner-verdict cache across the sweep** — why: only about 3 of 65 proofs repeat with the same inputs. Trigger: none. Evidence: `docs/tier-cycle/` ("Winner verdicts kept across the sweep (negative, reverted, 2026-10-13)"). Status: decided against.

## Sweep and miner throughput

- **In-memory lemma cache in the worker (the file goes)** — why: ceiling about 3% of busy CPU, about 0.4 s per sweep; recommended only "if any change is made". Trigger: measure what the reload costs first; none other stated. Evidence: `docs/tier-cycle/` ("A persistent worker for the sweep's children"); `docs/superpowers/specs/2026-10-15-sweep-worker-design.md` ("Expected gain, and how it is measured"). Status: parked.
- **Sweep workers, lanes and thread pools** — what: more parallelism or reuse across the sweep's processes and threads
  than is built. Built: a sweep runs each stage's mines, then its loops, `SWEEP_LANES` (default 2) at a time, each mine
  with its scoring threads (397dcf2; salt 1 cold 386 to 199-236 s, `docs/tier-cycle/`, "Lazy join steps, and sweeps
  in lanes"). Why parked, trigger and status per item:
  (a) *A worker pool inside a loop* (its mines and serves in parallel): within a loop each step reads files the earlier
  ones wrote ("A persistent worker for the sweep's children"; `docs/superpowers/specs/2026-10-15-sweep-worker-design.md`,
  "Parked"). Trigger: none stated. Parked.
  (b) *Reuse threads across tasks* (smallest step: a pool for the miner's prover threads): ceiling about 2-4%, below
  whole-sweep timing resolution; needs a scoped pool crate or unsafe code and a reset of task-local state ("Survey:
  reusing threads across tasks"). Trigger: none stated. Parked (not started).
  (c) *Persistent scoring workers carrying their memo*: no measurable gain, twice (before the join, job CPU 11.1 against
  10.4 s, 96b6e7e, kept as `docs/runs/2026-10-17/patches/score_pool.patch`; with it, run `2026-10-17-join-pool`, join searches 3.4% fewer and mine time
  equal, `docs/runs/2026-10-17/patches/score_pool_join.patch`), since a chosen rule touches most join traces; and since
  2026-10-18 ruled out on correctness: a memo carried across a worker's candidates made the miner's choice depend on
  scheduling, so each candidate is scored from an empty memo ("The miner sees the join", the carried-memo bullet;
  "Fixed by a memo per candidate"). Trigger: an exact invalidation test that keeps more entries per round. Decided
  against.
  (d) *Two timed sweeps at a time* (background jobs plus `wait` in a multi-arm script, as
  `docs/runs/2026-10-17/scripts/gen_cost.sh` and `gen_twin.sh` could have): two sweeps of 2 lanes of 6 mining threads
  are 24 threads against the 12-thread cap, and lanes take the same parallelism inside a sweep (`driver::sweep`,
  `SWEEP_LANES`). Untimed gates do run arms concurrently, their verdict being counts (`JOBS` in
  `scripts/gate/streams_ab.sh`). Decided against for timed runs.
- **Bound the class table's lookup memo** — what: `Classes::lookup`'s memo (values per term, and its answer) is a pure
  process-wide memo kept across a worker's tasks, like every `SharedMemo`, so it grows with every distinct term looked up
  (about 432 B of values each, plus subterms). Options: clear it per task, cap it, or key it per job. Why parked: the
  persistent worker keeps pure memos by design (`task.rs`), and growth measured so far is under the plan's 150 MB stop
  (largest `peakproc` +133 MB with the memo, +69 MB after the build's zip; short 3-loop gates). Trigger: a long sweep, or
  phase 2's step on every rewritten node, with peak commit past that stop or `Shared`/commit still climbing late in a
  run. Evidence: `crates/church-bv/src/classes.rs` (`Classes::lookup`), runs `2026-10-23-ct-memo-gate` and `-ct-zip-gate`
  (2026-10-23, final review I2); phase 2 built, on the old gate (run `2026-10-23-p2-gate-8`): memo peak 1690 terms in a
  worker process, largest `peakproc` 621 MB against 663 MB without phase 2, but its miner did almost nothing
  (`docs/tier-cycle/`, "Phase 2 in the rewriter"); past the domain, on the streams gate (runs
  `2026-10-23-streams-aa-*`, salts 1-10): memo peak 8857-9712 terms, largest `peakproc` 1538 MB, all of it the stream
  sequence's generation (1537 MB alone, run `2026-10-23-stream-sequence-mem`; `docs/tier-cycle/`, "The gate on the
  streams and its A/A baseline"), so the memo's share is still under the stop. Status: parked.
- **The class table's lookup beyond its domain, and under one lock** — what: `Classes::lookup` answers for nodes larger
  than the table's size or with an `lt` operand, by key values never refined to separate them; `step`'s verdict guards
  it, `canonical` (the twin filter) does not, so a false match can mark a law twin or trivial. And `lookup` computes a
  new term's values under the one process-wide lock, serializing the miner's threads; a known node that is not its own
  representative takes the lock twice (`rewrite_uncached`'s `lookup`, then `step`'s `rep`). Why parked: both were small on 2026-10-23
  (the lock was inside 835 profile samples with reallocation). Trigger: a twin-filter gate showing wrong merges, or a
  profile of a streams sweep showing the lock. Evidence:
  `crates/church-bv/src/classes.rs` (`Classes::lookup`, `canonical`), final review M2, M3 (2026-10-23); phase 2 on the old
  gate (run `2026-10-23-p2-gate-8`): no `CLASS_UNUSABLE` with phase 2, job CPU 746 to 42 s, so the lock did not show there; past the
  table's domain: on the held-out files `held_out_replacements_prove` finds 0 false matches (the key's refuter refutes
  none of the 155 replacements `step` cannot prove, of 1743), so `canonical`'s risk is unobserved there. The lock's share was counted on 2026-12-03 (`docs/superpowers/plans/2026-12-02-cleanup.md`, "TP2"): 1.96% of a cold sweep's samples on 6e5157e (3.16% for every lock, two thirds contended; blocked time is not in a sample profile), before TP1 replaced the eager stream build that held 0.78 of it with a parallel lazy filter, so that share was stale. Re-profiled on main at 10eeb5f0 (w3, run `2026-12-06-w3-tp2-prof`, 292,478 busy samples at 99% machine load, tables in `docs/runs/2026-12-06/tp2-profile.txt`): `Classes::lookup` is 3.42% inclusive, of which 1.80 is in `Mutex::lock` (3.12% for every lock, 1.87 contended) and about 0.45 in unlock; `rep` adds 0.22 under the lock; `stream_laws` is gone from the profile. So the lock is still about 2% of busy samples, an upper bound of about 2.5% on what a lock-free hit path saves in CPU, below the 4% A/A spread of a timed run here; time blocked on the lock was counted on 2026-12-07 (y1, `docs/runs/2026-12-06/tp2-wait.txt`): a counter on the lock itself (run `2026-12-07-y1-lockwait`, spike `docs/superpowers/spikes/2026-12-07-lock-wait-counter.patch`, 92% machine load) found 32.0 M lock calls in one cold sweep, 10.5% contended, 8.16 s waited in all, against 284 s of thread running time in a context-switch trace of the same sweep (run `2026-12-07-y1-tp2-wait`, 36% load; that trace has no stacks on switches, so its 259 s of address waits cover every lock, condition and park, not this lock). So waiting is about 3% of running time and the lock's CPU about 2.5%: a lock-free hit path is bounded near 5% of thread time, measured under load, where a preempted holder inflates waits. Status: parked (by decision, 2026-12-07, a1). Trigger: a sweep where the counter's waited time passes about 10% of thread running time (more lanes, or a larger table), or a profile showing `Classes::lookup` over about 6%.
- **Operator rows beyond gates: stateful, unary and miner-proposed rows** — what: three extensions of `docs/superpowers/specs/2026-12-06-operator-rows-design.md` left out of it. Rows for operators with state (add, sub, lt, shl1 as cells: an output and a next-state program over `x`, `y` and a state bit, and a `Last` finish for `lt`), which would replace the flags `carries`, `shift` and `rewrite/plan.rs#witnessed`'s other arms; `shr1` reads the next position, which no cell does, and stays written by hand. Unary rows. Rows the miner proposes. Why parked: no candidate needs a cell, a unary row saves nothing while an operator node has two operands, and miner-proposed rows wait on the vocabulary test. Trigger: the spec's vocabulary test passes and the next candidate is not a gate (cells) or comes from the miner; a one-operand term form (unary); or the user's call as a cleanup. Evidence: the spec, "The row" and "Goals, non-goals", 2026-12-06. Status: parked.
- **The sweep's allocator share (TP4)** — what: 8.47% of a cold sweep's samples are in the allocator's malloc and realloc paths (12.6% inclusive; run `2026-12-03-tp-prof` on 6e5157e), and no call site was opened. Why parked: not opened; the one arena tried since, the join's (TP3 (a)), bounded its growth at 2.36% and counted -1.5%, and TP3 (c), the reached set as an index into the store, was decided against unbuilt (at most 0.3%, may lose). Trigger: a call-site breakdown of the sweep's malloc samples on main showing one site over about 2%. Evidence: `docs/superpowers/plans/2026-12-02-cleanup.md`, "TP4" and "TP3", 2026-12-03. Status: parked.
- **Verdicts for replacements with a shift subterm** — what: past the table's domain `step` finds no proof for 4757-5272
  distinct replacements per streams sweep, every one with `shl1` or `shr1` in it, because `verdict` treats a `shr1`
  subterm as a free atom (so it misses facts like `shr1(-1, 0)` being a constant); those nodes fall back to the rules,
  which is sound but leaves the miner work the table could do. Options: fold constant shift subterms before atomizing,
  or give `verdict` a per-position prover for shifts. Why parked: by decision; no unsoundness, and phase 2's gate is
  measured with the fallback in place. Trigger: a streams gate where the miner's rules are mostly over shift terms, or
  the next change to `verdict`. Evidence: runs `2026-10-23-streams-aa-*` (`CLASS_UNUSABLE` lines in each arm's logs),
  `held_out_replacements_prove` (155 of 1743 without a verdict, 0 refuted), 2026-10-23. Status: parked.
- **Skip replay arms that only confirm determinism** — a `*_full` file replay once one replay has matched its source run; saves about 30% of a replay probe. Why parked: by decision (2026-10-17). Trigger: a replay probe with more than about 3 arms. Evidence: `2026-10-17-gen-twin` (full replay reproduced all 90 rule files). Status: parked.
- **Serving reuses join results across batches** — why: nothing to reuse and little to save. Served batches are disjoint slices of the stream, so no pair repeats; serving's joins over salts 1-10 reached 1.36M terms in 1090 batches (about 4 s at 3 µs per term, against 21-25 s for one cmp3d mine). Trigger: a stream whose batches overlap. Evidence: the `m.tsv` files of run `2026-10-17-join-sticky` (arm b), `docs/tier-cycle/`, "Carrying the workers' memo across rounds saves little". Status: decided against.
- **A lemma library that outlives the sweep (`LEMMA_KEEP`)** — why: speeds up nothing the benchmark measures (timings must stay cold), and `gate_cmp.py` removed the larger workflow cost; the survey recommends against. Trigger: many-salt studies of one build become routine. Evidence: `docs/tier-cycle/` ("Survey: a lemma library kept across sweeps"). Status: decided against (the survey recommends not).
- **Smaller kernel-check levers: binder wrapping per law (about 1%); `InferCache` kept across `ck` calls (at most 4.3%, needs context-keyed entries in the trusted kernel); `CHECK_FAST` in cold loops and mines serving** — why: small, or changes what a sweep proves. Trigger: none stated ("last" for the cache). Evidence: `docs/tier-cycle/` ("Survey: the kernel check's levers"). Status: parked (not built).
- **PGO on top of LTO** — why: gain over LTO (about -4%) is within noise; -6% against the default build and needs an instrumented build and training sweep on every code change. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Build flags: LTO, target-cpu=native, PGO"). Status: parked.
- **Bit-sliced screen vectors** (a term's screen values as n bit-planes of 204 bits instead of 204 `u128`s: 128 B at
  width 4 against 3264 B, one representation for every width; and/or/xor per plane, add and sub as a ripple carry over
  the planes; the tree-candidate index keyed by the planes). The memo is process-wide and never cleared. Why parked: it
  is about 11% of a worker's peak (56 of about 500 MB; the peak is set elsewhere in the first `rule_miner` task), though
  up to a third of its final commit (105 of 305 MB). A word chosen by width (`u8` up to width 8) was rejected as a
  per-width branch. Trigger: worker memory becomes a limit (more workers per lane, or the class table's per-worker
  memory), or `ValueMemo::fill`'s CPU share is worth a sliced evaluator (8.8% in the 2026-10-15 profile after the
  candidate index, 16.8-18.2% in two other profiles that day). At a mines' join
  budget of 100, `ValueMemo::fill` is 18.2% of the sweep's busy samples, about 17 points of it under the two stream
  builds and about 15 of those in `pool_conjectures`' exhaustive width-4 memos (run `2026-10-28-mjv-prof`). Those
  memos hold 4096 inputs, not the screen's 204, so this design would need 4096-input planes there (not measured). Since e1 (2026-12-10) `pool_conjectures` fills slices in `value_classes`, not a memo, so that share is no longer `ValueMemo::fill`'s.
  Evidence: `docs/tier-cycle/`, "One screen memo and candidate index per process", its size in a sweep (2026-10-23),
  and "Grouping the streams' terms, and the 2-growth build inside the 4-growth one" (2026-10-28). Status: parked (by
  decision, 2026-10-23).
- **Contention in the shared screen memo at more than 6 miner threads** — why: wall did not move with CPU; the lock may be the cause, not measured. Trigger: none stated. Evidence: `docs/tier-cycle/` ("One screen memo and candidate index per process"). Status: parked (untested).
- **Native Defender real-time-protection check when the service is running** — why: the `Component[2].fEnable` offset was not verified; the service is stopped on this machine (checked again 2026-11-22), so the tool falls back to one PowerShell. Trigger: verify the offset against `Get-MpComputerStatus` on a machine with the service up (the user's call). Evidence: `docs/tier-cycle/` ("Survey: workflow time outside the sweep"). Status: parked (untested).
- **Sweep-worker deferred bugs: unchecked Unix `dup`/`dup2` in `stdio`; case-sensitive `process_start` prefix match; a panic during flush leaves the std handle on a dropped `File`** — why: deferred as minor. Trigger: none stated. Evidence: `docs/tier-cycle/` ("A persistent worker for the sweep's children"). Status: parked.
- **A shorter quiet wait before each `runs time` round (`--quiet-secs` 10 against 60)** — why: the waits were 37 of `lazy-quiet`'s 69 minutes, but an A/A at 10 s under a busier machine gave 1 clean round of 9 (run `2026-10-19-lazy-aa-q10`), which cannot be told apart from the load having changed since. Trigger: A/B wall time matters again; the test is the two waits alternating in one session (an A/A at each), comparing clean rounds per hour and the noise around each run order's mean. Evidence: `docs/tier-cycle/`, "A shorter quiet wait before each round", verified 2026-10-19. Status: parked.
- **Cheaper first asks in the stream builds** — what: the once-per-process work `Classes::normalize` does for a term
  it has not seen (6.78 s, 14.8% of a quiet one-thread 4-growth build before `cd7dacb`; 1.00 s of it was
  `bitwise_holds`' exhaustive inputs, built once per process since F3, `docs/tier-cycle/`, "F3 landed"). Pieces,
  each exact: write the `CLASS_UNUSABLE` lines in one batch rather than one `println` each (1.04 s, about 100 µs a
  line); take the `TREE_BITS` read (`Setup::var`, which replaced `CARRY_CAP`: a string-keyed
  map and a lock) off the path of each of the 4.49 M steps that have a representative (not measured); carry verdicts
  and lookups across processes (5.73 s, needs a stored format and its invalidation). Why parked: found by a probe on
  one thread, not yet weighed against the sweep (the two builds were 46% of the busy samples at a join budget of 100,
  run `2026-10-28-mjv-prof`) or counted, and no milestone is bound by sweep throughput. Trigger: a count of the pin
  test showing normalize's misses still above about 10% of a build after `cd7dacb`, or a milestone bound by sweep
  throughput. Evidence: `docs/tier-cycle/`, "Why normalize is slow on a cold stream" (runs
  `2026-10-28-normalize-cold*`, 2026-10-28). Status: parked (the user's call, 2026-11-07).
- **Options held behind the filter, `show` and purge survey** — what: P1, mimalloc's purge off in the harness
  (`mi_option_set(15, -1)`, spiked and reverted: `docs/runs/2026-10-29/patches/purge_spike_on_ab9eeba.patch`);
  P2, `arena_reserve` at 256 MiB; P3, a mimalloc patch that keeps the purge expiry current. Decided against
  2026-10-29: S4, presizing `show`'s `String` (`Term::show` is 0.03% after S2). Landed, no longer held: S3, the sorts
  (2026-10-29; `docs/tier-cycle/`, "S3 landed": 0.63% of busy samples remain, the seeds sort's, which stays since its
  order picks the terms the growth samples); F2, a plan-free `normalize` for the open-law filter (2026-10-30; "F2
  landed": -2.4% in a count). Also landed: `Term`'s `Ord` as the text order, `show_cmp` deleted and the string-keyed sorts converted (2026-10-30; "Ord landed": +0.09% in a count, no speedup claimed). P1 landed 2026-10-30 in the harness, on the user's call ("P1 timed": the env var read -7.3% job CPU at one
  pinned thread, 8 of 8 rounds, peak memory unchanged; "P1 timed again": on the current base the env var and the landed build both read
  about zero, 3 clean rounds, peak memory unchanged). Why held (P2, P3): they matter only if purge-off leaves a gap, and there is no
  measured saving left to complete. Trigger: the F2-exe rerun of the three arms (falsifier in "P1 timed again") brings the -7.3% back and the
  landed build falls short of it, or peak memory grows; then P2 or P3. Evidence: `docs/tier-cycle/`, "Survey: the
  open-law filter, `Term::show` and mimalloc's purge" (profile `2026-10-29-zerofill3-prof`, 2026-10-29), its "P1 spike"
  paragraph, "P1 timed" (run `2026-10-30-purge-time3`) and "P1 timed again" (run `2026-10-30-p1-time2`). Status: P1 landed (equivalent to the env var, saving not reproduced on the current base); P2 and P3 held. Also parked: a
  timed four-thread P1 A/B (`purge_time_land.sh <old> <new> 8 4 3300`); 14 launches on 2026-10-30 (`2026-10-30-p1-time4t{,2..14}`) were all
  refused by the quiet-machine gate (other sessions' `manifold` and `rustc` jobs, games), so the only four-thread evidence is the untimed
  spike (-10.6%). Trigger: a quiet machine (`run.ps1 -Timed` accepted).
- **The interner's floor under the driver** — what: after its stream build the driver keeps 739 MB live, 701 MB of it
  the term interner (7.29 M nodes of 64 bytes, 445 MB; 128 MB of cells; 128 MB of outgrown cells never freed), and the
  candidates' terms cover 32% of those nodes. Ways to cut it: free or avoid the outgrown cells (128 MB); a 56-byte node (56 MB,
  the operator as a byte); build the streams where their garbage can be dropped whole (a child process that hands the
  candidates back, or a cache file of them: about 300 MB of nodes and, by the growth rule, 96 MB of the live cells and
  all the outgrown ones, computed and not built; the build's peak leaves the driver); an interner whose nodes can be freed (the same saving, and `Term` stops being `&'static`). Why parked: a
  design choice, and since e1 a driver commits 1569 MB at its build's peak against an arm's 12 GB cap. Trigger: driver memory
  limiting how many arms run at once. Evidence: `docs/tier-cycle/`, "What stays live after the stream build: 701 of 739 MB is the interner, and the candidates' terms cover a third of its nodes (f3, 2026-12-10)". Status: parked by decision (g1, 2026-12-10).
- **Operators as an `enum Op`, with their bit-level and kernel forms in the rows** — what: replace the `usize`
  operator ids (`rewrite/term.rs`'s `ADD` to `SHR1`) with an `enum Op` whose `info()` gives the typed row, so the wildcard
  dispatchers become exhaustive matches and a new operator is a compile error wherever it needs handling. A gate's
  forms are read from its row since 2026-12-07 (`docs/superpowers/plans/2026-12-07-operator-rows-stage1.md`: bit form,
  circuit, witness and machine step come from `OpInfo::truth`), so what remains by hand in `Node::Op` order is the
  rows without a truth table: `ops_for`'s and `witnessed`'s `ADD`, `SUB`, `LT`, `SHL1`, `SHR1` arms (both end in
  `unreachable!`), `Machine::step` (a row with no truth table is a delay cell if `SHL1`, else an adder, a subtractor
  unless `ADD`; `lt` is `sub`'s borrow; `parse` rejects `shr1`), and the test `operators_match_a_bit_at_a_time`'s
  `by_bits` (by name for the rows with no truth table, ending in `_ => panic!`); `classes::STAGES` names its operators and is not tied to `OP_INFO.len()`. Why parked:
  by decision 2026-10-29, typed rows alone landed (`7637e88`) and this was surveyed as a separate change. A one-byte
  `Op` would make `Node` 24 bytes instead of 32 (its size is asserted in `rewrite/tests/term.rs`) and each interned
  node 8 bytes smaller, which moves the addresses terms hash by (`op_hash`) and the memory per term, so it needs its
  own count. Trigger: the user's call, or a new operator that is not a gate (a gate is one row). Evidence: the call
  sites above (2026-10-29, re-read 2026-12-07). Status: parked (by decision, 2026-10-29).
- **`fill_op`'s zip list as a function of the table** — what: `rewrite/values.rs#fill_op` lists `zip_word::<W, 0>` to
  `zip_word::<W, 7>` by hand; generate the list from `OP_INFO`. Why parked: by decision 2026-12-07 (stage 1 of the
  operator rows, deviation 1): the list's type is `[fn ..; OP_INFO.len()]`, so a row added without its entry fails to
  compile, and the edit is one entry. Trigger: a row added or reordered where the list's order went wrong unnoticed
  (`operators_match_a_bit_at_a_time` would fail), or a third hand list of the same shape. Evidence:
  `crates/church-bv/src/rewrite/values.rs`, `fill_op` (2026-12-07). Status: parked.
- **One copy of the adder formulas** — what: a full adder's sum and carry are written three times in
  `crates/tatic-wasm/src/encoding/`: the `Gates` trait's `sum3` and `maj` defaults (`tables.rs`, over any gate value),
  the free `sum3` and `maj` over `Expr` beside them (used by `assoc_side` alone since 2d21854c), and inline
  with witnesses in `good.rs`'s `good_ripple` and `good_lt_word`. An `Expr`-valued `Gates` impl would delete the free
  pair, and `GoodOps` could build the ripple's. Why parked: by decision 2026-12-07 (stage 1, deviation 2): the stage
  moved the trait and left its users' shape alone. Trigger: a change to the adder (another carry form), which today
  must be made in three places. Evidence: the three sites above (2026-12-07; users re-read 2026-12-29). Status: parked.
- **Bare operator constants in `match` arms and `==` tests are not guarded** — what: `scripts/check/op_site_check.sh`
  counts operator names in `Node::Op(..)` patterns, `matches!` tests and `[..].contains` lists only; a bare constant as
  a `match` arm (`ADD => ..`) or in `o == LT` is not counted, so a new row can still meet a wildcard, a panic or an
  `unreachable!` arm there (`rewrite/plan.rs#witnessed`, `machine.rs#Machine::step`, `machine/lag.rs`, `classes.rs`).
  Why parked: by decision 2026-12-07 (stage 1): those forms cannot be told from ordinary constants by a text guard; an
  `enum Op` (entry above) makes them exhaustive matches. Trigger: a new row that hits a panic or `unreachable!` arm at
  run time. Evidence: the four files above (2026-12-07). Status: parked.
- **One value memo shared by the streams** — what: one process-wide exhaustive width-4 memo for every stream's
  `pool_conjectures` instead of one per stream. Why: only 12.6% of the 8.11 M fills at 4 growths repeat another
  stream's (19.8% at 2), and the 7.09 M distinct terms would take 29 GB at 4096 bytes each. Trigger: none stated.
  Evidence: `docs/tier-cycle/`, "Grouping the streams' terms, and the 2-growth build inside the 4-growth one" (run
  `2026-10-28-stream-probe`, 2026-10-28). Status: decided against (2026-10-28).
- **Binary formats for the sweep's text files: task results (C7's `key<TAB>value` channel), rule libraries (`rules.txt`, `laws_extra_*.txt`), law files (`laws_text`), the `m.tsv` tables** — why: each is KB-sized and written once per task, the payloads are terms already printed as text, the text is the evidence a reader greps and diffs, and a binary form needs a reader for every consumer (scripts included). The lemma cache, the one large and hot store, is already binary (`TLC1`, `tatic_kernel::bin`). Trigger: any of these files reaching MB or showing in a sweep profile (parse or format time). Evidence: the writers in `crates/church-bv/src/driver.rs` (`laws_extra_*`, `m.tsv`), `laws_text` in `search.rs`, the lemma cache's `TLC1` format in `lemma_cache.rs` (2026-10-21; the prefs and joinability-unit files no longer exist, checked 2026-10-27). Status: parked (by decision, C7 ruling 2026-10-21).

## Term representation and canonical forms

- **One term type shared by the three term languages (w3)** — what: the source `Term` (`crates/tatic/src/lang/term.rs`),
  church-bv's `op(a, b)` terms and the kernel's `Expr` are three types with no shared form; a shared one would name a
  term by a content hash, so a second process or a wire format could exchange them. Why parked: no consumer, and a cost
  on the hot path: church-bv's terms are hash-consed pointers and `Term::op` costs 42 to 87 ns a call, against 385 to
  401 ns for blake3 over the node's 66 bytes alone, 458 to 587 ns with the table lookup, and 248 to 268 ns behind an
  id-keyed cache (replay of two recorded jobs' op calls; the larger one's extra is 1.6 to 5.1% of its cold wall and 9.2
  to 28.8% of its warm wall). The walks the types could share are already one helper each (`Term::map_subterms`,
  church-bv's `Term::map_children`). Trigger: a second process needs tatic's or church-bv's terms. Evidence:
  `docs/superpowers/spikes/2026-12-01-w3-blake3-replay-spike.patch`, run `2026-12-01-w3-spike`, verified 2026-12-03
  against its log. Status: parked.
- **Unordered binders and commutative canonical forms** — what: three linked options, held together. (1) The source
  `Term`'s binder: keep positional `Abs` chains (recommended), labelled holes filled by name (Garrigue style), a
  sequent-shaped `Cut` node over a record of typed holes (source `Term` only), or hole records in the kernel. (2) A church-bv law key that sorts commutative children (`add`, `and`, `or`, `xor`)
  and minimises over variable renamings, replacing `twin_key` (`crates/church-bv/src/search.rs`) and the class-table
  route for dedup at any size. (3) A named-hole merge count over the test corpus, the cheapest test that could reopen
  labelled holes. Why parked: by decision (2026-12-01), until the next tag (v0.15.0, tagged 2026-12-03); the prefix core text went first.
  First-occurrence parameter reordering merged none of 318 distinct test-suite roots (the one merge was the planted
  `\a b. R2 a b` / `\a b. R2 b a` control in `crates/tatic/src/jit/specialise/tests.rs`) and changed 52, all its
  subterm merges joining functions of different meaning; under renaming plus commutative swaps, 295 of 5130 church-bv
  laws are duplicates (`held_lt` 243 of 1000; the cause, found 2026-12-06: the old `twin_key` left a swap unsorted at any node with an `lt`
  below it, and below the root's children in terms larger than the table). Trigger: the next tag is cut (met by v0.15.0: put (1) as a Decide group and
  run (2)'s first step: `twin_key` over `held_lt`, behind a counted A/A since it changes the served sets). Evidence:
  `docs/superpowers/spikes/2026-12-01-b1-binder-canon-spike.patch` (runs `2026-12-01-b1a-canon2`,
  `2026-12-01-b1a-dump3`; the law counts from the script `b1b_dup.py` inside it), verified 2026-12-01. Status: (1) and (3)
  held for the user's revisit (put 2026-12-06 with positional `Abs` chains recommended; answer: "revisit later");
  (2) decided 2026-12-06 (m1): the key is class-canonical with commutative children sorted at every node (`twin_key`); letting the class table hold `lt` under operators, which would fix the cause, was weighed and not
  taken (its table growth is unmeasured; "The class table's `lt` sort" above). The key landed and is neutral on the
  default mine (`docs/tier-cycle/`, "The law key sorts commutative children at every node: neutral on the default mine, and `held_lt` at size 11 runs short (m1, 2026-12-06)").
  `held_lt.txt` is redrawn under the new key at a fixed size 11 (decision o1; `docs/tier-cycle/`, "`held_lt.txt` redrawn at a fixed size 11 from four salts (o1, 2026-12-06)").
  Resurvey of (1) and (3), 2026-12-10 (k2, read-only; research workflow `wf_9ecd2c9f-d80`), answered 2026-12-10 (l1, user):
  positional `Abs` chains stay, and the shape is not closed: it stays open for exploration, so (1) and (3) are parked,
  not decided against, and no hold remains. What it found: no option deletes a concept (arity is derived by
  `crates/tatic/src/jit/shape.rs#peel`, captures are a sorted set, names live beside the term, so only the order of a
  function's own parameters is a choice); no consumer of an order-free identity exists (the JIT cache is keyed by the call's count and the
  root's hash, and the gate proves and installs each term alone, every lambda occurrence its own position); and since
  2026-12-01 more rests on position (one dispatch table per site class at the callee's width, the `parse(print(h)) == h`
  law). The b1 count above is narrower than it reads: its corpus was the strings `parse` saw in the lib and golden tests
  (old syntax, no generated terms), it reordered chains without rewriting call sites (its "merges of different meaning"
  are that), and its patch no longer applies (the old parser is gone). The options as they stand: positional chains;
  positional plus a key kept off the term (behavioural, below); an order-free binder in `Term` (labelled holes and the
  `Cut` node are one option); hole records in the kernel (the kernel never sees the source `Term`). Three derived
  variants were rejected: a permuted-eta step in the specialisation checker, a call node carrying a permutation
  (breaks on partial application), and a church-bv-style job header (a second variable kind).
  The count that replaces b1's (m1, 2026-12-10; runs `2026-12-10-m1-dump`, `2026-12-10-m1-dup-report`;
  `docs/superpowers/spikes/2026-12-10-m1-binder-dup-spike.patch`): 1902 distinct roots, the 317 closed terms among the
  349 strings the lib and golden tests parse and the 1800 generated terms of `compile_fuzz` and `closure_containment`
  on their seeds; 1172 have two or more parameters (1161 two, 11 three). Each root's outputs were taken on a battery
  closed under permutation (the JIT's samples and 40 seeded vectors; 50,000 eval steps a call) and minimised over the
  permutations of its arguments; its hash was minimised over every sound reordering of its parameter chain (a `rec`'s
  saturated self-calls reordered with it; 2386 reorderings checked against the outputs). Of 1099 roots with any
  output, 747 output classes: 352 roots duplicate another with the arguments as written, and permutation merges 10
  more classes (3 among the 55 parsed roots, 8 among the 1047 generated, 10 in the union). Reordered hashes merge 4 of 1172 roots (the
  two projections `(lam (a b) a)` and `(lam (a b) b)` among them). The 10 are projections, functions of one argument
  placed first or second, and two pairs of hand-written loops whose counter and accumulator swap places with
  different bodies; only one of the 10 groups shares a reordered hash. So a syntactic order-free binder reaches 4 roots, a
  behavioural key 10 classes, and neither the 352 plain duplicates. Limits: equal outputs on a battery are not a
  proof, almost every root has two parameters, and (3)'s named-hole count is bounded by the 4 (inference: a merge
  that respects labels is also a permutation merge).
  The 352 plain duplicates, by what the function reads (n3, 2026-12-10; runs `2026-12-10-n3-dump`,
  `2026-12-10-n3-plain-report`, the same patch): 98 among constant functions (98 classes, 196 roots), 78 among
  functions of one parameter (118 classes, 196 roots; the two projections hold 38 and 31 roots), 174 among functions
  of both (526 classes, 700 roots), 2 among three-parameter roots. 142 classes carry them: 130 hold generated terms
  only, 5 parsed only, 7 both. The large two-parameter classes are the generators' one loop,
  `(rec f (n acc) (if (le n 0) acc (f (sub n 1) (op acc x))))`, with payloads equal after a `let` or a redex is
  reduced, a dead branch dropped, or an arithmetic identity applied (`(mul acc 2)` and `(add acc acc)`, `(mul n acc)`
  and `(mul acc n)`). So they are the generators' doing, and what would merge them is reduction plus the kind of key
  church-bv's laws have, not a binder. What reduction alone merges (o2, 2026-12-10; runs `2026-12-10-o2-dump`,
  `2026-12-10-o2-normal-report`, the same patch): `crates/tatic/src/jit/specialise.rs#specialise` changes 891 of the
  1099 roots (8386 steps) and afterwards 58 of the 352 duplicates share a hash; sorting the operands of `add`, `mul`
  and `eq` on top makes it 60. No reduced hash is shared across two output classes. The other 292 need what the
  specialiser did not do then: a branch on a literal condition dropped, constants folded, an arithmetic identity. Since
  2026-12-11 it does the first two (`docs/tier-cycle/`, "The fold step (2026-12-11)"; r1, 2026-12-10, measured
  specialise and fold to a fixpoint as merging 118 of the 352), so what is left needs the identity; an arithmetic identity needs a law step church-bv cannot state (it has no `mul`), and the fold survey ranked a canonical form applied by the checker first, not built (`docs/tier-cycle/`, "The fold step (2026-12-11)").
- **A step budget that literal-dense terms outgrow** - what: `verify/spec_check.rs#MAX_STEPS` (256) bounds βv, distribute and fold steps together, and the fold step lengthened the longest census certificate. Why parked: no census trace reaches it. Trigger: a census or held-out term whose trace is cut at `MAX_STEPS`. Evidence: run `2026-12-11-fold-pipe-after`'s `longest certificate` line (227, `at MAX_STEPS: 0`), `jit/specialise/tests.rs#a_trace_cut_at_max_steps_among_folds_is_a_valid_prefix` (a cut trace is a valid prefix, so a longer one loses specialisation, not correctness), verified 2026-12-11. Status: parked.
- **Substituting where the first-use rule refuses** - what: an operator argument whose parameter is unused, or first used in an arm of an `if`, under a lambda, or after a call or a `div`, stays a `let`, which compiles to a second function and a call. Substituting there drops or reorders the argument's `TypeError`, so it holds only for a typed term: it needs a typed-only kind in the checker, and v0.18 removed the last one. Why parked: none of the 275 compositions the rule serves needs one. Trigger: a workload that counts such sites. Evidence: `crates/tatic/src/verify/spec_check.rs` (the header's βv paragraph, `reached_first`) and `verify/spec_check/tests.rs#spine_steps` (the refused rows), verified 2026-12-28; `docs/tier-cycle/`, "An operator argument used once and first is substituted, and the table step is deleted (2026-12-28)". Status: parked.
- **A `let` as a frame slot** - what: an operator argument whose parameter is used twice or more, computed once into a scratch local of its caller and read at each use, in place of the second function and the call it compiles to today. Why parked: the machine model's prover refused that code against its source in a probe ("the machine returns but the source branches", at widths 8 and 64; a wrong control got the same message, so the cause is not shown: that the source reading has no binder and needs a `let` case there and in the walk is an inference); and writing the argument at each use instead is larger on 734 of the 800 compositions measured. Trigger: a workload of operator arguments used more than once on which the call's cost is measured. Evidence: run `2026-12-28-n1-held-local` (`docs/runs/2026-12-28/patches/v18_held_local_probe.patch`), `crates/tatic-wasm/src/machine/source.rs`, verified 2026-12-28; `docs/tier-cycle/`, "An operator argument used once and first is substituted, and the table step is deleted (2026-12-28)" and "What the table step adds on compositions, apart from substitution (2026-12-28)". Status: parked.
- **A duplication policy for the distribute step** - what: a distribute step copies the argument into both arms, so a
  term can be within `jit/compile.rs#MAX_TREE_NODES` as a source and over it once distributed; `try_compile` then
  declines the specialised term and the pipeline installs the source
  (`jit/compile/tests.rs#a_checked_specialisation_that_does_not_compile_falls_back_to_h`). Since the fold step a copied non-value argument also costs gate build work, not size (two census terms; the ablations and numbers are in `docs/tier-cycle/`, "The fold step (2026-12-11)"). Why parked: by decision (j1,
  2026-12-11). The two census terms that pay for a copy still cost far less than their source form, the census terms
  whose trace copies a non-value cost about half their gate work before the fold, the hand-written terms hold one
  small copy, and no term is near the tree cap (counts in the same finding; the pipeline replay's form and tree
  columns, `docs/runs/2026-12-11/scripts/dist_form.py`). Surveyed and
  not built: gating the trace cut before the copy as well and installing the cheaper form; a join point (a new
  checker step kind, and the closures come back); a size threshold (the if-headed call left behind does not
  compile, so the term falls back to its source). Trigger: a census or hand-written term whose folded and
  distributed form costs more gate work than its source form, or one that installs its source only because its
  distributed form is over the tree cap. Evidence: the two findings (distribute, fold), run
  `2026-12-11-k-copy-census2`, verified 2026-12-11. Status:
  parked.
- **`reducible` seeing through `if` arms** - what: `((lam (x) (if c (lam (y) A) (lam (y) B))) v a)` with a capturing
  closure `v` used in `A` is not inlined: `jit/specialise.rs#reducible` counts `x`'s occurrence as under a lambda left
  unapplied, though the distribute step would apply it. Why parked: by decision (spec
  `docs/superpowers/specs/2026-12-11-distribute-step-design.md`, "Docs"). Trigger: a census term that keeps such a
  closure. Evidence: the spec, 2026-12-11. Status: parked.
- **The checker's `Step` as a bare redex hash** - what: delete `verify/spec_check.rs`'s `Kind` enum and let the
  checker pick the rule from the redex's head (an application is beta, a lambda is eta). Decided against (s1,
  2026-12-10): a wrong-kind step is rejected by name today, and the parked `Kind::HoistInvariant` ("Closure
  specialisation's V1 and C") could not be told from a redex's head, so the enum would come back with it.
- **A duplicate filter in the fuzz generators** - what: skip a generated term that repeats an earlier one, by outputs
  or by hash, so a fuzz run covers more per seed. Why not: equal outputs are not equal terms, and a compile fuzz wants
  the different structures (a filter by outputs would drop a third of the two-parameter roots, most of them distinct
  programs for the compiler); exact repeats are 118 of `compile_fuzz`'s 1000 seeds and 28 of each 400 of
  `closure_containment`'s, each repeat still runs its own argument trials, and skipping them buys what raising the
  seed count buys while moving the seed numbers the tests' comments cite. Evidence: the `REPEAT` lines of run
  `2026-12-10-o2-normal-report`, verified 2026-12-10. Status: decided against (o3, 2026-12-10; proposed and withdrawn
  in the same session, on the count).
- **Op identity: the row's meaning** — what: an operator is a handle on its `Word` row of the
  `tatic_wasm::wasm::table` row table, found and hashed by the row's name (`crates/tatic/src/lang/term.rs#PrimOp`, since
  2026-12-26: the name is taken, and a new `Word` row is an operator); `div` and `mod` are partial rows
  (`crates/tatic-wasm/src/wasm.rs`, the `div` and `mod` rows, `Dom::DIV` and `Dom::NONZERO_SECOND`). What stays parked
  is an operator whose identity is the row's meaning, down to the operator as a checked term (the strongest form), which
  wants the shared term type (the first entry of this section). Why parked: decided out of the prefix core text on
  2026-12-01, and no consumer needs an operator that is not a row. Trigger: a checked definition of an operator (the
  vocabulary milestone), or the shared term type landing. Evidence:
  `docs/superpowers/specs/2026-12-01-prefix-core-text-design.md`, "Goals" and its non-goals line ("op identity as the
  row's meaning"); `crates/tatic/src/lang/term.rs#PrimOp`, verified 2026-12-26. Status: parked.

## Code hygiene


- **A shared children walk for `Shape` (AR8)** - what: one helper giving a `Shape`'s child terms, for the walkers that remain (each matches on `Shape`: `jit/compile.rs`, `gate.rs`, `gate/reach.rs`, `gate/reach/scan.rs`) and any `classify` consumer that recurses the same way; `scan_for_closure_calls` and the provers' walkers went in the commit `proof: delete the model provers`. Why parked: left out of SR2 to keep it a pure move; not yet shown that the consumers (`build_node`, the gate's reading) share a walk rather than per-shape translations. Trigger: a new `Shape` case that has to be added to more than one walker. Evidence: SR2 in `docs/superpowers/plans/2026-11-04-cleanup-restructure.md`, `crates/tatic/src/jit/shape.rs#classify`, `crates/tatic/src/jit/compile.rs`, `crates/tatic/src/gate.rs`, `crates/tatic/src/gate/reach.rs`, verified 2026-12-05. Not part of this: the parameter slot `arity - 1 - v` is written four times (`crates/tatic/src/jit/shape.rs#local_index`, `crates/tatic/src/gate.rs#read_var`, `crates/tatic/src/gate/reach.rs`, `crates/tatic/src/verify/decompile.rs`) and the chain peel again in `crates/tatic/src/testing/closure_trace.rs` and `crates/tatic/src/verify/spec_check.rs`, by design: the gate, the decompiler and the specialisation checker are trusted because they share no code with what they check (`crates/tatic/src/testing/independence.rs`); the one copy with no such reason, `specialise.rs`'s own spine and chain helpers, now calls `shape.rs`'s (m4, 2026-12-10). Status: parked.
- **Module cycle in `jit/`** - what: `compile <-> lower_wat` through `CompiledFragment`, `Item` and `Decline`; moving them beside the IR would remove it. (The other cycle, `ir -> shape -> lower_wat -> ir` through `cmp_instr`, ended in v0.7: the `PrimOp` to row map is now `PrimOp::name` over the one wasm table (v0.8 T3; `tatic_wasm::wasm::table` since 2026-11-13), and `shape` does not import the lowering.) Why parked: SR2 was a pure move. Trigger: a further `jit/` split. Evidence: `crates/tatic/src/jit/lower_wat.rs` imports, `crates/tatic/src/jit/compile.rs#CompiledFragment`, verified 2026-11-08. Status: parked.
- **Cite forms `cite_check` does not read** - what: a bare `§N` with no path beside it, the second title of a two-title cite, cites into `PARKED.md`, `ROADMAP.md` and `docs/*.md`, and TOUR directory cites matched anywhere in the directory. Why parked: a one-off scan found every bare `§N` and second title resolving; only five old cites into `PARKED.md` name no entry (probably deleted when fixed, which a guard would have to allow). Trigger: a wrong cite of one of these forms found by a reader, or a renamed PARKED entry. Evidence: `scripts/check/cite_check.pl` header, `scripts/check/tour_check.sh`, verified 2026-11-05. Status: parked.
- **"Above" and "below" across section files** - what: back-references in the one-file-per-section docs that crossed a file boundary in the verbatim splits (DOC1, DOC2); a scan of each file's first six lines found two with no referent left and one still resolvable by number; later lines were not scanned. Why parked: no cite is broken, and the splits were verbatim on purpose. Trigger: the next edit of such a section, or a reader losing the referent. Evidence: the opening lines of `docs/tier-cycle/`, "Kernel scaling and the id arena" and "Kernel memos, interning and substitution", verified 2026-11-05. Status: parked.
- **A crate for the machine-state reader (`tools/runs/src/state.rs`)** - why: one 192-line std-only file with one extra user (`crates/church-bv/src/host.rs`, `#[path]`), documented on both sides; a fifth workspace member costs more than it removes. Trigger: a third user, or `state.rs` needing a dependency (`church-bv` must stay free of `regex` and `windows-sys`). Evidence: `host.rs#state`, verified 2026-11-05. Status: decided against (2026-11-05).
- **Typed lemma keys (`CLOSED`, `tree_proof`'s lemma key, `Machine::key`, `shared_lemma`)** — why: no speed value (formatting is 0.0% of the profile); a cleanliness item. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Structural term equality (kept, 2026-10-12)"); `docs/superpowers/plans/2026-10-12-proof-plans.md` ("Tasks"). Status: parked.
- **The miner's chosen rules in an output file** — why: the miner logs `RULEMINER chosen`/`drop` lines and the driver parses them; a file would stop that parsing, but it changes no result. Trigger: none stated. Evidence: `docs/tier-cycle/` ("Structural term equality (kept, 2026-10-12)"). Status: parked.
- **Unification passes #4-#7 (atomize only vars/add/sub/lt; delete hand-written `x+0` arms; `pos_law` for `bitwise_law_k`; ADD assoc/comm into `rules()`)** — why: no law found that #4 proves; #5-#7 change proof sizes, timing or ordering. Trigger: #4: shifts-over-adds become a goal; others none stated. Evidence: `docs/superpowers/specs/2026-10-05-loop-summary.md` ("Unification passes (2026-10-09/10): done and parked"). Status: parked.
- **Kernel work instrumentation (`record-defeq`: per-traversal visit counts, beta steps, nodes built, the defeq log, `law_work_report`, `walk_counts_on_hard_queries`) and the `kernel_lazy` evaluator** — why: deleted from the trusted kernel (38 probe sites, 26 hand-numbered slots); their findings are in the tables of `docs/tier-cycle/`, "Instruction count as a metric", "Lemmas as kernel parameters", "Kernel cost calibrated against time" and "`kernel_lazy` on today's conversions". The total is now `kernel::work()` (0cf04c6, always on, one tick per worker call, no feature flag), so a revert is no longer the way to get a work count. Trigger: a question that needs the per-traversal split (not the total), or a second evaluator to test `def_eq` against; restore with `git revert 306a968` (expect merges against later kernel changes, C6's `Checker` first). Evidence: commit 306a968, 2026-10-21. Status: parked (removed by decision, C11 ruling 2026-10-21).
- **Ignored probes nothing cited** — (a) nine (`scaling_probe`, `skeleton_probe` with `add_mode`'s skeleton modes, `add_comm_scaling`, the 64-bit conv add, `profile_add_zero_n256`, `raw_table_probe`, `machine_lemma_probe`, `lemma_overhead_probe`, `three_var_probe`), commit 7865865, 2026-10-21 (C13); (b) the 2026-09-30 bitvector spec's probes (`shared_carry_scaling`, `proof_size_scaling`, `add_zero_lemma_scaling`, `add_comm_rejection_probe`, `add_shared_zero_scaling`, `whole_check_time`, `table_lookup_cost_by_size`), `tree_proof_cost_by_carries` and `crates/tatic/tests/proof_scope.rs` (scoped against unscoped universal proofs, DAG against tree size), cleanup CU7, 2026-10-27; (c) the proof builders only tests called, with their tests, commit 2d21854c, 2026-12-29: tatic-wasm's toN view and `eq_lit_sound`, the GoodBool0 lowering (`good_bool0` to `lower_bv_bits`), `lemma2` and the helpers of `good_and_lemma` and `good_xnor_lit`, `or_disjoint_proof` (with the ignored `or_disjoint_scaling`), `good_tuple`, `add_not_proof`, `add_shared` and `add_identity_proof_shared`, `table_app`; church-bv's `carry_chain_law`, `find_constant_carry`, `two_var_law` and `BitFn`. Why: no live doc, script or entry named them; only done specs, read as history. Trigger: one of their questions coming back; restore with `git revert` of the named commit. Status: parked (removed by decision).
- **Counters as return values (machine fallbacks, cycle cuts, join cost returned by rewriting rather than accumulated in the job)** — why: by decision 2026-10-21; the rewrite-context plan (`docs/superpowers/plans/2026-10-21-rewrite-context.md`, D1) moves them into `Job`, and cleanup C2 (2026-10-22) turns the callers' before/after delta reads into one `Job::measured(budget, f)` / `Job::spent(f)` call returning a `Spent`. Trigger: the delta reads grow again or cause a bug. Evidence: after C2 (2026-10-22, `grep -nE "= *job\.(rw\.(budget|fallbacks|cycle_cuts)|join_cost)|\(job\.rw\." crates/church-bv/src/*.rs`) no caller snapshots a counter. What is left: `Job::spent` itself and the rewriter's own memo and replay bookkeeping (`rewrite_memo`, `check_replay`, `rewrite_law`'s per-side budget in rewrite.rs). Status: parked.
- **Class-table loose end (final review M6, 2026-10-23)** — the table pin and `class_hash` use std's `DefaultHasher`, whose algorithm a toolchain update may change (the pin would fail with the table unchanged). (Its other half, M7's hand-written mimalloc declarations, was replaced 2026-11-22 by `libmimalloc-sys` with its `extended` feature as a direct dependency; v3's `purge_delay` id, which the binding does not name, is `job::MI_OPTION_PURGE_DELAY`.) Why: latent, no wrong answer today. Trigger: a toolchain bump failing the pin. Evidence: `crates/church-bv/src/classes.rs` (`class_hash`, `the_full_table_is_pinned`), 2026-11-22. Status: parked.
- **A search or space-growth counter beside `kernel::work()` (f2)** — what: a second deterministic counter for the cost `work()` leaves out, so a model reward or a library comparison tracks build time where `work()` ranks it wrong. Why parked: `work()` already tracks per-law time at rho 0.93-0.97, and a `rule_step` search tick (h2) tracked 0.26-0.33 and was reverted; search (`rewrite_plan` with the class table build, the join) is 3-4% of a held-band build. The only gap found is the mined library, which cuts time per work unit by 10-20% (interleaved ABAB on band 17: 545 against 667 us per 1000 work units; sequential runs overstated it at 30-35%) while `work()` rises 4%; a space counter (nodes pushed, reallocations, copy volume) does not explain it (pushed tracks `work()` at 0.42-0.47 per unit; reallocations are rare; copy volume is equal between arms). Trigger: a consumer that must rank library or plan choices by time and sees `work()` mis-rank them by more than that 10-20%; then profile cache behaviour, not counts. Evidence: `docs/tier-cycle/`, "Work in place of M, replayed" and the three paragraphs after it (runs `2026-10-30-work-vs-m-spike5`, `-build-prof-h17b`, `-space-growth-spike`, `-space-growth-abab`), 2026-10-30. Status: decided against a counter for now (parked: the remaining gap is unexplained).

- **Learned target-cost model** — what: a model of how fast the target code runs, trained from `wasmtime` timings of lowering candidates, ranking lowerings beside size- and M-scored mining; untrusted, so a wrong model costs speed only. Why parked: needs a measured run-time gap to show anything (v0.16 supplied the arithmetic-depth workload, `docs/corpora/hd-own/cases.txt`), and the belief layer it was to sit on was deleted (see "Belief layer stage 2"). Trigger: a run-time gap on that workload; or (amended 2026-11-12) two gate-proved forms of the same term whose run time differs by a measured, engine-caused gap. The first such gap is the self tail call: `return_call` against `loop` costs 1.5 against 0.25 ns per iteration on wasmtime 42 to 51 (`docs/tier-cycle/`, "v0.8's build: measurements and checks"). It needs no belief layer, since the label is one measured ratio per engine version. Both forms are proved since 2026-11-12, and the lowering always picks the loop form (`docs/superpowers/specs/2026-11-12-proved-loop-form-design.md`); a learned choice needs a second gap, or an engine on which the loop form loses. Evidence: `docs/decisions/2026-10-31-learned-target-model.md`; the "Compile hot transformations" entry. Status: parked (Set and Br adopted 2026-11-12, as a fixed choice).
- **Execution-learned model for an unformalized target** — what: a model learned from executing instructions on a target with no formalization (native ISA), giving sample-tier equivalence only. Why parked: the installation gate accepts only kernel proofs over every input, so sample-only installs need a policy decision first. Trigger: a decision to allow a sample tier, or a target whose formalization is out of reach. Evidence: `docs/decisions/2026-10-31-learned-target-model.md`; the "Native ISA semantics below wasm" entry. Status: parked.
- **Belief layer stage 2: score unprovability (or the cheap path's misses)** — what: the counts and logistic arms, the grouped-fold comparison and the paired bootstrap of `docs/superpowers/specs/2026-10-31-belief-layer-design.md`, rerun with "unproved" as the negative class. Status: decided against (2026-11-01, f1: not run; predicting `verdict`'s miss is predicting a deterministic function that costs milliseconds, with no consumer). The belief layer (`belief.rs`) was deleted 2026-11-14 in aed1363, restore with `git revert aed1363` or `git show aed1363^:<path>`. Evidence: `docs/tier-cycle/`, "The belief layer's calibration milestone stops at its first gate".
- **LLVM InstCombine tests as a corpus for the table and mined rules** — what: the integer-only functions of `llvm/test/Transforms/InstCombine` (about 1,700 entries of typed `.ll`) translated into the loop's term language, as a second external corpus beside Souper's. Why parked: by decision (2026-11-01): far larger translation work (an LLVM IR parser, filtering memory, casts, vectors, floats, `mul`/`div`) and a less fixed selection than Souper's `test/Infer`; the Souper corpus ran first (2026-11-01: the table changes 10 of 52 terms and nothing is left for a mined rule; `docs/tier-cycle/`, "Compiled evaluation, the wasm JIT and a formal target machine"). Trigger: the table or mined rules matter on external code and a wider sample is needed (not met by Souper). Evidence: directory listing read 2026-11-01 (file contents not opened). Status: parked.
- **Stage-1 callee-tables final-review minors (m4, m6, m7)** - what: (m2, closed by stage 2: the duplicate-width check in `pairing` is deleted) (m4) none for modules with no combinators (they now validate; unreachable at install because `well_typed` refuses a parameter called as a closure); (m6) the pairing loop is O(T^2) plus O(T*R) outside the kernel work budget, a denial of service only on a forged list; (m7) the sim tests' `by_width` helper makes table index equal width (the tatic gate tests catch an index/width mix-up), and `gate_within` is `pub` where `pub(crate)` would do. Why parked: none affects soundness (final whole-branch review of `callee-stage1`, 2026-12-04, no critical or important findings); by instruction not fixed in the review pass. Trigger: a table list forged at scale (m6; stage 2's pairing loop is per call site and still outside the work budget), or a test-helper change (m7). Evidence: `crates/tatic/src/gate.rs#pairing`, `crates/tatic/src/gate/tests/gate.rs`, verified 2026-12-04; m1, m3 and m5 fixed (`gate::header_check`, the width-0 refusal in `pairing`). Status: parked.
- **Stage-2 task-3 review minors (m3, m4, m7)** - what: (m3) `crates/tatic/src/gate/reach.rs#Slots::solve` calls `members()` once per fixpoint pass and those calls are not charged to `WALK_STEPS` (only hops are), and since S2 neither are `sites_agree` (hops times members), `kinds_agree` and `reach` (a member list cloned per event; whole-branch review of S1 and S2, 2026-12-15); the number of passes is bounded by steps / sites, so it is a cost note on trusted code, not a hole; (m4) `crates/tatic/src/gate.rs#source_fn` takes 9 arguments, of which `positions`, `sites[owner]` and `nested[owner]` all come from `Reach`: passing `&Reach` and the owner would shrink it and remove a seam; (m7) `CompiledFragment::records()` and `sources()` index `out[*pos]` with fragment data, so an `Item::Func` with `pos > entry_pos` panics when called directly; `gate::build` refuses it first (a608d5f3; pre-existing, not from task 3). Why parked: none affects soundness (review of 3f755f4, 2026-12-04); a refactor of `source_fn`'s signature is a seam change for the stage-2 owner to settle. Trigger: m4 when `source_fn` next changes (stage 2 task 4/5); m3 if a gate-work census row shows `members()` cost; m7 when a forged fragment is fuzzed. Evidence: the named functions, read 2026-12-04. Status: parked.
- **The 100-table cap (stage 2 task 5)** - what: `jit/lower_wat.rs#MAX_TABLES` = 100 (wasm's table limit) makes `lower` decline a module with more distinct site classes, so `try_compile` is `None` and the term runs interpreted; the table list is one table per class, and one more for a class called by one of its members (`PARKED.md`, "The guard by class costs a table for each guarded owner and 8 to 29% of the gate's work"). Cost measured: 4 of the 746 call-cycle census terms (742 `Accepted` at 2^23), and `over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs` read 296/300 compiled under its old `compiled_count == SEEDS` assertion (run `2026-12-04-cc-s2-suite`); that test now states the bound instead: every seed that does not compile is declined for `compile::Decline::TableCap` (`compile_specialised_why`), and at most 4 of 300 may be (run `2026-12-05-s1-fuzz-debug3`); with the cap lifted the 4 compile and are `NotCovered` over the 2^21 work budget (run `2026-12-04-cc-s2-cap4-2`). Since the distribute step no census term and no seed of that test reaches the cap (`docs/tier-cycle/`, "The distribute step (2026-12-11)"), and the test pins 0 of 300. Why parked: by decision (s1, user, 2026-12-05): keep the decline and state the bound in the assertion. Rejected: merging classes until 100 fit, and one table per width with a per-site guard. Trigger: a census row that the cap declines and the budget would not, or a term class that needs more than 100 tables and matters. With the cap lifted all four are `Accepted` at 2^23 (run `2026-12-04-cc-s2-cap4-23-2`, work 5.6 to 6.6 M), so the cap alone is what keeps 742 of 746 at 2^23. Full hashes: bc27d0d6423658c5637bdfd3fb6f15225a4596e523c57ae6b55bd722cdcdbf38, 414869e57829df214b8bfc3ef9d7115d4f20876d7a57d2265364ffe31a4470f8, f6f0b15a58924d9b4de97853ed3400dbd19b6ea1f1e7125b94b2891d9aff6ff9, e9a55bf336f3ec1d9d7c5fa8f6406442625239abbee78d1668b679485f64e6a1. Evidence: `docs/superpowers/specs/2026-12-03-callee-certificate-design.md`, "Stage 2 result", verified 2026-12-05. Status: decided (by decision, s1).
- **Stage-2 callee-classes final-review minors (m4 to m7, D5)** - what: (m4) the 4 terms the cap declines were installed by `prove_closure_expr` on main; stage 3 deleted that prover, so they are interpreted and no prover is left to install them (2107 calls against 2111 in the cleanup plan's RC1 census; the spec reports them as not compiled, not as lost installs); (m5) `gate::build` does not check `frag.entry_pos == reach.positions.entry()` (sound today: `sources == terms` plus `sources[entry_pos] == h` forces it, but implicitly; a one-line check makes it explicit); (m6) `gate()` can return `Accepted` without a `WellTyped` token (only `prove_install` requires one), and F3 is load-bearing for empty classes (main gave `Rejected(Walk)` there): make `gate` take the token; (m7) `lower` declines only an owner with fewer classes than calls (`short`), extra classes are caught by the gate's count check (sound, a builder-bug surface); (D5) optionally spec design e's D5 (re-run on a class-miss trap, since a trap now surfaces as `Err(EvalError::Trap)`, not a fallback). Why parked: none is a soundness hole by itself (final whole-branch review of `callee-stage2`, 2026-12-04, minors by instruction not fixed in the review pass; D5 is a design question for the user). Trigger: a change to `reach.rs`, `shape.rs` or `gate::build`, or the user choosing D5. Evidence: `crates/tatic/src/gate.rs#build`, `crates/tatic/src/gate.rs#gate`, `crates/tatic/src/jit/lower_wat.rs#lower`, run `2026-12-03-gatecov-census-fr` (the four terms), verified 2026-12-04. Status: parked.
- **Release builds can read a builder Bug as TableCap (s1 review minor)** - what: `compile_candidate` keeps the furthest `Decline` over its attempts (TooLarge < Outside < Bug < TableCap), and the `Bug` variants come from `builder_bug`, which panics only under `debug_assertions`; in a release build a builder bug on one attempt could read as a `TableCap` decline from another, so the table-cap fuzz test's `Decline::TableCap` check would not see it (the tests run in debug, where it cannot hide). Why parked: theoretical, tests run in debug; reordering the decline ranking would be a design change. Trigger: running the fuzz tests in release, or a release-only miscompile report. Evidence: `crates/tatic/src/jit/compile.rs#compile_candidate`, read 2026-12-05 (review rv, 2026-12-05). Status: parked.
- **Decline-only tests of the deleted model provers (stage 3 task 2 review, minor 3)** - what: five properties were asserted only as a prover's decline and have no test now: an over-applied literal lambda, an `If` with an Int branch and a closure branch, a parameter called through a capture at the wrong arity, inconsistent call arity, and recursion combined with closures. Why parked: `well_typed` (F3) declines ill-typed terms before the gate reads them, so the gate no longer sees most of these shapes; a test needs a term-by-term look at which layer declines it. Trigger: a regression where an ill-typed closure term is installed. Evidence: deleted `proof/tests/closures.rs` in 3871cf3 (`git show 3871cf3^:crates/tatic/src/proof/tests/closures.rs`), verified 2026-12-05. Status: parked.
