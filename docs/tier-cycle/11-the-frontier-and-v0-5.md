## The frontier and v0.5

### The frontier: the probe and the gate (2026-10-24/25)

*The frontier past the loops' sizes (2026-10-24; run `2026-10-24-frontier-probe`, 7.7 min; throwaway probe
`classes::probe_frontier`, `docs/runs/2026-10-24/patches/frontier_probe.patch` on 8d190d9, reverted; scripts
`docs/runs/2026-10-24/scripts/frontier_probe.sh`, `frontier_watch.sh`).* Class-table spec §7 (phase 3) asks for the
frontier by law size; the loops serve laws up to size 13 (two growths of representatives up to size 9, two nodes per
growth), and ROADMAP v0.5 wants held-out laws larger than they serve. The probe grows the 56 streams at `HELD_SALT`
three and four times (`stream_laws`, budget 20000 per level, interleaved as `stream_sequence`), takes each odd band's
first 1000 laws, and runs the held-out check (`CHECK_FAST`) on each under salt 6's three loop rule sets (run
`cache-check-1`) and under no mined rules (the table alone). Free share = laws proved with no whole-term machine proof,
of 1000; best loop / worst loop / none:

| growths | band 11 | band 13 | band 15 | band 17 |
|---|---|---|---|---|
| 3 | .93 / .91 / .79 | .79 / .76 / .69 | .76 / .72 / .63 | |
| 4 | .93 / .91 / .79 | .79 / .76 / .68 | .75 / .72 / .62 | .69 / .66 / .60 |

- **Cheap, once.** Three growths: 132428 laws in 137 s; four: 229415 laws in 212 s (band 15 77296, band 17 84279),
  peak commit about 3.3 GB. Held-out files are written once (`regenerate_held`), so a sweep pays none of it; each extra
  band costs the gate about 1.3 s per loop. (The probe script's own watchdog matched nothing, since the output path
  reached the exe through the environment, so only the four-growth run's peak was measured.)
- **The 50% line is past size 17.** The free share falls 14 points from band 11 to 13, then 4-6 points per band: about
  .69 at 17 with the loops' rules and .60 without. A threshold at 50% would read "beyond the largest band" for every
  arm, so it cannot be the headline; the per-band shares are.
- **Mined rules carry to sizes the loops never served.** Over the table alone, the loops' rules free 12-14 points at
  band 11, 8-11 at 13, 9-13 at 15 and 6-9 at 17: mining's gain shrinks slowly with size and stays well above the
  spread between loops (2-4 points).
- **Bands 11-15 do not depend on the growth count.** Three and four growths give the same shares within 1 point, so
  the extra growth only adds band 17.
- About 3-13% of each band is not proved at all under `CHECK_FAST` (27-130 laws, most with no rules); M counts them
  with the machine proofs, as the gate does.

*The frontier on the gate (2026-10-25; plan docs/superpowers/plans/2026-10-24-class-table-phase-3.md; runs
`2026-10-24-held-15-17-2`, `2026-10-24-phase3-baseline`).* The held-out set has four bands now: `held_15.txt` and
`held_17.txt` beside 11 and 13, each band drawn from the fewest growths that reach it (`held_levels`: 2, 2, 3, 4), so
11 and 13 are unchanged and 15 and 17 are byte for byte the probe's above. Every arm checks each band under its three
loops' rules and under the table alone (no mined rules), and the gate prints one `bands` line per arm. The baseline,
an A/A of 489cdd7 on salts 1-10 (untimed, 2 arms at a time, 57 min), pooled over salts and loops (free share; M per
1000 laws checked: the check keeps the laws plausible at widths 1-6, 1000, 999, 997 and 994 per band, so 30 loops'
M per band is the column times 30 times that count over 1000, 2307, 6414, 7569 and 9385):

| band | loops' free share | table's | gain (points) | loops' M | table's M |
|---|---|---|---|---|---|
| 11 | .923 | .762 | 16.1 | 76.9 | 238.0 |
| 13 | .786 | .693 | 9.3 | 214.0 | 307.3 |
| 15 | .747 | .635 | 11.2 | 253.1 | 365.1 |
| 17 | .685 | .602 | 8.3 | 314.7 | 398.4 |

- **Repeats.** A and B agree on every number; M 1718, rules the same in 30 of 30 loops. The table's lines are
  identical in all 20 arms (it does not depend on the salt), and salt 6's lines for 15 and 17 equal the probe's
  (same rules). The loops mined 45-73 rules each (mean 57.9).
- **The held total changed scope.** `held` in the salt and total lines is now the loops' M over all four bands
  (25675 here); the old two-band total is bands 11 and 13 of the per-band sums, 2307 + 6414 = 8721, the 2026-10-23
  baseline's exactly. The ablations driver's "held-out rise" now guards bands 15 and 17 too.
- **What a change must move.** Mining's gain falls from 16 points at band 11 to 8 at band 17 but stays well above the
  spread between loops (salt 6: 3-4 points at 15 and 17), so the gain at the largest bands is the frontier's measure;
  no band nears 50% (decision D2 of the plan: no threshold).
- **The baseline from 2026-10-26** was ab6f4a7 (the three-variable pool, no lookahead, and the every-input fallback;
  "Kept: the every-input fallback" below), arm B of `2026-10-26-everyinput-ab`: M 1562, held-out M 21905, and per band
  (the table's columns unchanged):

  | band | loops' free share | gain (points) | loops' M |
  |---|---|---|---|
  | 11 | .942 | 18.0 | 57.7 |
  | 13 | .820 | 12.7 | 180.3 |
  | 15 | .787 | 15.2 | 213.2 |
  | 17 | .718 | 11.6 | 281.5 |

  New levers gated against its exe, `2026-10-26-everyinput-exes\E.exe` (later baselines: "Landed: fresh slices of n = 319" and the "Landed 2026-10-30" paragraph below) (the numbers above, which 23b89fa repeats, are
  `2026-10-26-pool3-exes\H.exe`'s; 411aacf's are `2026-10-26-keep-exes\K.exe`). The three exes' arms for salts 1-10
  are in the untimed gates' `ARM_CACHE`, so arm A reruns nothing until `streams_ab.sh` or `runs.exe` changes (they are
  part of the cache key).

### Definitions and transfer for v0.4 (2026-10-25)

*Where a loop's definitions should come from (2026-10-25; v0.4 design; run `2026-10-25-held-unsettled`, about 1 min,
throwaway scripts `defprobe.py` and `held_unsettled.sh` with their output in the run folder).* v0.4 was to build
definitions as a vocabulary of the enumerators, mined per loop (decided 2026-10-25; since the rescope that day one of v0.4's levers, `ROADMAP.md`; decided against 2026-10-26, "They do not transfer" below; the alternatives are parked in
`PARKED.md`, "A library of mined definitions that outlives the loop" and "Defined operators inside `Term`"). The probe
asks which laws a loop should compress into definitions: (1) the served laws its rules left to a whole-term machine
proof, or (2) every law it served. A definition is a fragment of 2-4 operators cut from a subterm, its holes the cut
subterms and variables (one hole per distinct subterm); one use saves its operators less one; each loop keeps its top
5 by total saving. Corpora: the 30 loops of arm A of `2026-10-24-phase3-baseline` (300 laws served per loop, 39.1 left
to a machine proof on average; laws not proved at all print no line and are left out). The held-out laws each loop
leaves to a machine proof were recovered by rerunning the gate's held-out check on salts 1-3 (9 loops) with its
`MACHINE` lines kept; its counts equal the baseline's.
- **Source (1) is not noise.** 4.97 of its 5 definitions per loop occur in at least 3 of the loop's ~39 laws.
- **Source (2) finds what the rules already settle.** Its lists are nearly the same in every loop: association chains
  (`add(□, add(□, □))` and `add(add(□, □), □)` in 30 of 30 loops, `xor(□, xor(□, □))` 30, `xor(xor(□, □), □)` 21), shapes
  the fixed `assoc` rules normalize, plus `sub(□, sub(□, □))` (28). Source (1)'s lists vary by loop and are mostly
  `sub` under other operators (`sub(□, sub(□, □))` 29 loops, `and(□, sub(□, □))` 22, `sub(sub(□, □), □)` 12,
  `shl1(sub(□, □), □)` 9). The two lists share 1.4 of 5.
- **Source (1)'s definitions carry to larger held-out laws, and to the unsettled ones more than the rest.** Share of
  held-out laws holding one of the loop's definitions, on those left to a machine proof against all of the band
  (salts 1-3): (1) .45/.37 at 11, .56/.35 at 13, .52/.37 at 15, .53/.38 at 17; (2) .63/.69, .62/.64, .64/.68,
  .71/.69. Saving per unsettled held-out law: (1) 1.06, 1.82, 1.74, 1.98; (2) 1.11, 1.59, 1.76, 2.33. So (2) touches
  more held-out laws and saves as much on the unsettled ones, but evenly on settled and unsettled laws, with shapes
  the rules already handle; (1) is enriched 1.2-1.6 times in the unsettled laws.
- **What the probe cannot see.** Saving is a proxy: a definition pays only if the miner finds a rule over it that
  settles laws, and an association chain's rules exist already. All but 28 of the 300 top definitions have 2 operators (27 of the 28 in source
  (1)). `shl1`'s unused second argument shows as a hole (`shl1(sub(□, □), □)`); a definition of it would take one
  argument fewer.
- **The miner's pool is not where reach is short (run `2026-10-25-pool-bottleneck`, about 9 min; patch, script and
  totals in its folder).** Each loop's 300 served laws under its final rules leave 741 stragglers over the 30 loops
  (24.7 a loop; fewer than the 39.1 served with a machine proof, since later batches' rules settle earlier laws).
  Mined again on those stragglers (as the loop mines: `RULEMINER_FAST=1`), a pool of right sides up to 7 nodes instead
  of 5 (415,788 terms instead of 5,804, more than a vocabulary of 2-operator definitions at size 5 would add) covers
  358 instead of 355. Every straggler already has a candidate from the size-5 pool; the 9-node pattern cap cuts 300
  patterns, 171 of which have a right side. 302 of the 355 laws covered are covered by rules over 3 or 4 variables:
  the cross-side route (subterms and patterns up to 13 nodes, `RULEMINER_VARS` 4), not the pool. So a vocabulary in
  the pool would buy about 1%; if definitions buy reach, it is in the cross-side route's caps, or in what the 386
  uncovered stragglers lack.
- **Nor are the cross-side caps (run `2026-10-25-cross-caps`, about 12 min).** The same stragglers mined with the
  cross-side route's caps at 17 nodes and 4 variables cover 373 of 741 (355 now); at 25 and 6, about no cap, 375. The
  candidate cap (400) is never reached (at most 133 a loop). So no reach a vocabulary could give the miner covers more
  than 20 of the 741 (2.7%); 366 stay uncovered with every size cap lifted. Reach through definitions has no lever
  in the miner as it stands; the deficit is in what the 366 lack.
- **What the uncovered stragglers lack: a prover for `shr1` (run `2026-10-25-uncovered`, about 3 min; classifier patch,
  `classify.py` and `classes.txt` in its folder).** Of the 386 stragglers left uncovered under the current caps, 355
  are laws the rewriter never closes (`UNPROVED`), and all 355 have `shr1` (322 with both arithmetic and bitwise
  operators, 33 arithmetic only). `Machine::parse` refuses `shr1`, so nothing proves them; that is 48% of all 741
  stragglers. The other 31 are machine-proved laws, 28 of them with no equal pair of subterms across the sides short
  of the whole sides (only a whole-law rule covers them). All but one uncovered straggler has candidates; 149 have a
  proper equal pair. Median 10 operators a law. The parked prover is `PARKED.md`, "A prover that knows what `shr1`
  means".
- **A third of the gate's M is `shr1` laws nothing proves (run `2026-10-25-m-shr1`, about 4 min).** The serve check
  replayed on each of the 90 batches of arm A under the rules that batch had (every batch's M equal to its `m.tsv`
  row), patched to name the laws it does not prove: M 1718, of which 545 are unproved and all 545 have `shr1`; only 4
  of the 1173 machine-proved laws have it. The share is the same in every batch (32%, 33%, 31% for batches 0-2):
  mined rules cut the `shr1` laws (253, 151, 141) as fast as the rest (549, 305, 315), not faster. Nothing in vocabulary or the
  miner's caps reaches them; and since M counts machine proofs too, a prover lowers M only through the rules it lets
  the miner keep (next bullet).
- **Even free `shr1` rules cut M by only 6% (run `2026-10-25-shr1-oracle`, A/B gate, salts 1-10, 76 min untimed).**
  Arm B is HEAD (6d3d20c) with an oracle in the miner's rule proof (`Prover::holds`): an arithmetic rule with `shr1`
  that nothing proves is kept when it holds exhaustively at widths 1-4 over at most 5 variables (`probe.patch` in
  `2026-10-25-shr1-oracle-exes`). Arm A (unpatched, same commit) gave the baseline's numbers salt for salt. B kept 120
  `shr1` rules in its final loops against A's 31 (661 rules against 577), and M fell 1718 to 1620 (-5.7%, every salt
  4-14 lower): the unproved laws 545 to 445, the machine proofs 1173 to 1175. Held-out M 25675 to 23581 (-8.2%); free
  share 11 .923 to .938, 13 .786 to .810, 15 .747 to .765, 17 .685 to .698; job CPU 7481 to 3963 s. So 445 of the 545
  `shr1` laws stay unproved with rules that cost nothing to prove, and a `shr1` prover that only admits rules is worth
  at most about 100 of M at this miner (why: next bullet).
- **Most of the rest is laws seen first, not laws the miner misses (run `2026-10-25-why-uncovered`, about 3 min).**
  Batch 0 is served with no rules, so its M (803 of 1718, both arms) is out of any rule's reach; the oracle's cut is all
  in batches 1-2, 915 to 817 (-10.7%), its `shr1` share 292 to 192 (batch 0's 253 assumed unchanged, as its M is). And a
  served law the loop's rules miss is one the miner closes once it has seen it: arm B's 30 loops mined again on their
  own 300 served laws under their final rules, with the oracle (`BNECK3` in the run's `probe.patch`), leave 489
  stragglers and cover 416. Of the 73 uncovered (41 unproved with `shr1`, 31 machine-proved without, 1 machine-proved
  with), every one has candidates matching its normal forms that prove, and no candidate closes it alone. So what M
  measures in batches 1-2 is how far rules mined from earlier batches carry to laws not yet seen, not the miner's reach
  on what it has seen.
- **`shr1` rules carry to unseen laws as well as the rest, and better with the oracle (run `2026-10-25-held-shr1-2`,
  12 min).** The held-out check of every band under no rules and under each loop's final rules, arms A and B, naming the
  unproved laws (`probe.patch` in the run folder). With no rules nearly every held-out `shr1` law is unproved (81-123 a
  band, 1-5 machine-proved) and no other law is (155-280 machine-proved). Share of those laws the final rules make free,
  `shr1` against the rest, by band 11/13/15/17: arm A .65/.33/.41/.36 against .70/.31/.28/.19; arm B .84/.56/.56/.48
  against .70/.31/.28/.19. Held-out M per loop, A to B: `shr1` 251.5 to 179.1 (-29%), the rest 604.4 to 607.1 (the
  totals 855.9 and 786.2 match the gate's). So a `shr1` prover's rules would carry; but most held-out M is laws without
  `shr1` that the rules leave to a machine proof (604 of 856), and those carry worst as laws grow (.19 at band 17). The
  check's `CLASS_UNUSABLE` lines (e.g. `shr1(add(x, x), 0) = and(x, shr1(-1, 0))`) are class-table replacements
  `verdict` cannot prove, as it takes a `shr1` subterm for an atom, not mined rules refused: those nodes fall back to
  the rules (`PARKED.md`, "Verdicts for replacements with a shift subterm").
- **Laws without `shr1` take about a rule each, and at band 17 half stay out of reach even when seen (run
  `2026-10-25-held-seen`, 111 min).** For each arm-A loop, the held-out laws without `shr1` its final rules leave to a
  machine proof (run `2026-10-25-held-shr1-2`), mined under those rules as the loop mines (HEAD build): band 11, 1434 of
  1437 covered with 1127 rules (0.79 a law); band 17 (29 of 30 loops: the 30th's mine reached a join step 69 levels deep, past
  `StepPath`'s 64 bits, and hung after the worker panicked; fixed in 15d7223 and c29cff1, it then covers 91 of 199
  with 77 rules, run `2026-10-25-join-depth-repro`),
  3451 of 6892 covered (50%) with 2696 rules (0.78 a covered law), and the 400-candidate cap hit in 12 of the 29 mines
  (band 11: 139 candidates a mine). The rules are small (mean left side 4.5 and 4.3 operators) and 86% and 69% have 3+
  variables; the same rules recur across loops, as the loops see the same held-out laws (157 and 472 distinct). So a
  rule mined on one law rarely closes another: what carries poorly to unseen laws is rules in general, not `shr1`
  rules, and at band 17 the miner's candidates also run out.
- **Lifting the rules to their most general provable form carries nothing further (run `2026-10-25-rule-lift`, 6 min
  untimed; v0.4's first lever).** Every distinct rule of arm A's 30 final rule sets (1287) made as general as still
  proves, greedily: a left-side constant to a fresh variable (alone or with the same constant on the right), or one
  occurrence of a repeated left-side variable to a fresh one, each step screened (`is_law`) and proved by the miner's
  `Prover` (built-in rules only, width 4; `lift.patch`, `miner::lift_probe`). 460 lift (433 constant steps, 174 of them
  on both sides, and 1 split), 284 of them only by freeing `shl1`'s unused second argument. Each loop's rules with its
  rules lifted, through the gate's held-out check, against the originals' (run `2026-10-25-held-shr1-2`; an A/A on s1
  l1 b17 matched): free share 11 .923 to .922, 13 .786 to .786, 15 .747 to .748, 17 .685 to .686; held-out M 25675 to
  25652 (-0.1%), loops better and worse about evenly at 11 and 13 and 2 to 1 at 15 and 17; exhausted laws at 17 71 to
  35. Most constants cannot be freed (827 rules lift not at all, and 284 of the 460 only free `shl1`'s unused
  argument), and where one can, reach does not move: what a rule lacks to carry is its shape, not its generality.
- **Rules mined on laws close them but few others: their left sides are law-sized (run `2026-10-25-rule-transfer`, 10
  min untimed).** Each arm-A loop's final rules plus the rules its held-seen mines chose (3900 over 60 mines), through
  the held-out check of every band, against the loop's rules alone (`xfer.sh`, `xfer.py` in the run folder). Of the
  laws the loop's rules leave unfree (machine-proved or unproved), the seen rules make free: mined on band 11, .624 of
  band 11 (seen) but .044, .048 and .034 of bands 13, 15 and 17; mined on 17, .330 of band 17 (seen), .131 of 15, .084
  of 13, and at band 11 they lose 144 laws (-.062): rules made for large laws break small ones. Within a mine,
  half or more of the laws closed (.61 on 11, .50 on 17) are closed by rules that close exactly one, and closure falls
  with the left side's size: on band 17, left sides of 1 and 2 operators close 3.32 and 2.19 laws each, 5 and 6 close
  1.00 and 0.88; 1584 of the 2773 band-17 rules have left sides of 5 or 6 operators. A left side that size matches
  few laws: in each band's held-out laws as written (not normal forms), 88-97% of the rules that closed one law match a
  subterm of under 1% of the laws, as do 94-96% of a sample of 300 of the loops' own rules; rules that closed two or more
  are smaller (3.4-3.5 operators against 4.6-4.7) and match more (mean 1.1-2.7% against 0.4-0.9%). So a mined rule is
  mostly a fragment of the law it was mined on, and carries as far as that fragment recurs.
- **Capping the rules small carries less in all, though more per rule (run `2026-10-25-xsize-ab`, 48 min untimed).**
  The gate A/B with the miner's cross-side route capped (subterms and pattern of size at most 9, arm A, or 7, arm B,
  against the hardcoded 13; `xsize7.patch` in `2026-10-25-xsize-exes`), against arm A of `2026-10-25-shr1-oracle`.
  The two caps agree (rules the same in 29 of 30 loops): below 13 the cross-side route adds next to nothing beyond
  the pool route. The loops keep 467 final rules against 1738; M 1718 to 2207 (+28%), held-out M 25675 to 33740
  (+31%), free share 11 .923 to .822, 13 .786 to .725, 15 .747 to .687, 17 .685 to .637 (table alone .762, .693,
  .635, .602); job CPU 7481 to 4090 s an arm. Per rule the small ones do carry further: above the table they free
  12.8e-5 of band 11 and 7.5e-5 of band 17 each, and the 1271 rules the cap removes 7.9e-5 and 3.8e-5. But the large
  rules still free about 60% of what the rules free on every band, held-out included, so a size cap is no lever:
  what would carry is small rules the miner does not yet find, not fewer large ones.

### The pool over three variables and every-input proofs (2026-10-26)
- **A pool route over three variables finds them: held-out M -6.9% (run `2026-10-26-pool3-ab`, 62 min untimed).**
  Small rules came only from the pool route (patterns over at most two variables, a smaller equal term from the pool
  of terms up to 5 nodes), and every rule over three or more from the cross-side route, tied to one law's two sides.
  Arm B lets the pool route abstract into three variables, with `v2` in the pool (10280 terms, 1361 distinct
  functions, against 5804 and 617); `lt` patterns stay over two, on an estimate of 3.7 GB for the `lt` index over
  three that was wrong (about 105 MB; see "Kept" below) (`pool3.patch` in `2026-10-26-pool3-exes`); the cross-side route unchanged, so the arm only adds candidates
  (about 10% more a mine). Arm A, HEAD, repeats the baseline exactly (M 1718, held 25675). B: M 1718 to 1672 (-2.7%),
  held-out M 25675 to 23897 (-6.9%, lower on every salt), free share 11 .923 to .926, 13 .786 to .797, 15 .747 to
  .768, 17 .685 to .709: the gain grows with the band, the first lever whose reach does. Rules 1738 to 1665; left
  sides of 1 to 3 operators over three or more variables 146 to 267, of 5 or 6 operators 1070 to 922 (mean 4.31 to
  4.09 operators). The cost: job CPU 5451 to 10019 s (1.84x). Against the `shr1` oracle's ceiling (held-out M -8.2%,
  run `2026-10-25-shr1-oracle`) this is most of that size at no new prover. Throwaway: keeping it is its own change.
  Where the CPU goes (the mines' `RULEMINER time` lines, summed over the 60 mines of each arm): candidate generation
  stays at about 1 s; the scoring rounds take 1554 to 3136 s and the rule-set evaluations 737 to 1080 s. Rounds 7602 to
  11211, with the main path's (a winner or a rollback each) 2183 to 1981, so the lookahead's greedy paths
  ("Preferences and rival orientations in the miner") take about 5400 to 9200: a round's winner now has a rival (another
  right side of its own left side) that gains more in 63 rounds against 21, and the lookahead keeps the rival in 11
  against 2. Each round also scans more candidates (163 to 205; the gain bound skips 39% of scorings against 43%). So the
  cost is rival swaps, each checked by two whole greedy paths; more winners come with a rival likely because a small
  pattern over three variables has several equal small terms in the pool (not measured).
- **With small rules, the lookahead buys nothing: take the rival (run `2026-10-26-lookoff-ab`, 48 min untimed).** The
  3-variable pool with the lookahead off (`lookoff.patch` in `2026-10-26-lookoff-exes`): arm A always takes a round's
  rival (`ABLATE=lookrival`), arm B its winner (`lookwinner`, no rival swap), against the lookahead's arm B of
  `2026-10-26-pool3-ab` (M 1672, held-out M 23897, job CPU 10019 s). Rival: M 1665, held-out M 23992 (+0.4%), job
  CPU 4007 s, below HEAD's 5451 (the lookahead also ran in HEAD's mines); free share .926/.796/.768/.708 against
  .926/.797/.768/.709. Winner: M 1702, held-out M 24534 (+2.7%), 4119 s. So rival swaps matter and the paths that
  check them do not, here; untested: the lookahead off with the two-variable pool, where it was added ("The cold loss
  is a greedy path loss").
- **Kept: the pool over three variables, `lt` too, and no lookahead (6078bfd, 411aacf; run `2026-10-26-keep-ab`, 38 min
  untimed, JOBS=3).** `POOL_VARS = 3` (`Pool` in `miner/candidates.rs`); `lt` patterns over three as well (the index's working
  set is about 105 MB: peak working set per process 334-356 MB in lookoff-ab's rival arm, 441-452 here); a round takes
  its rival when the rival gains more and proves, else its winner. Against HEAD 23b89fa: M 1718 to 1665 (-3.1%),
  held-out M 25675 to 23992 (-6.6%, lower on every salt), free share .926/.796/.768/.708; work counts (interp) 0.76x;
  job CPU 6719 to 5206 s under 40-68% other load. Every mine's results equal lookoff-ab's rival arm, so `lt` over
  three variables chose no new rule on these salts; it stays because it removes a special case.
- **At the loops' width, every-input proofs prove every `shr1` rule the oracle admitted (run `2026-10-26-blast-spike-run`,
  81 s; spike, `blast.patch` in `2026-10-26-blast-spike`, reverted).** The loops prove at width 4 (`miner/laws.rs`, `laws`),
  so the oracle's exhaustive check decides a rule there; the spike turns it into a kernel proof: per output position, a
  case split over all k x 4 input bits whose leaves the kernel checks by evaluation (`lemma_n`, a Bool claim, since the
  split's motive is Type1 and a vector equality is Type2), joined by `cong_n` (`k_var_law_to`), any operator alike.
  On the 219 distinct `shr1` rules in the oracle arm's final rules (`2026-10-25-shr1-oracle`): all 219 check, 199 of
  them beyond the current `Prover` (with no mined rules); build and check per rule by variable count k: k 1, 30 rules,
  under 0.01 s; k 2, 27, 0.02 s; k 3, 160, mean 0.41 s, max 0.74; k 4, 2, mean 7.1 s (about 16x per variable, as the
  2^(4k) leaves predict). False rules fail (two hand cases). The mines prove only their winners, lazily (`400 provable
  candidates of 400 proposed`, filter 0.0 s), so as `Prover`'s fallback it would cost about 0.4 s per `shr1` winner
  over three variables. It proves at width 4 only: the loops' width, not the JIT's. (An SMT solver later found no
  counterexample to the band-15 held-out laws at widths 4 to 64: `docs/tier-cycle/`, "The held-out laws under an SMT
  solver (2026-11-19)".)
- **Kept: the every-input fallback (ab6f4a7; run `2026-10-26-everyinput-ab`, 32 min untimed, JOBS=3, arm A from
  `ARM_CACHE`).** `prove_rule` (`rewrite/rules.rs`) tries its routes, then, for a rule of at most `EVERY_INPUT_BITS` = 12
  input bits (three variables at width 4), the spike's every-input proof (`every_input_law`). Against 411aacf: M 1665
  to 1562 (-6.2%), held-out M 23992 to 21905 (-8.7%, lower on every salt; the oracle's was -8.2% on the older baseline,
  "Even free `shr1` rules cut M by only 6%"), free share .942/.820/.787/.718 (1.0 to 2.4 points above 411aacf per band); work
  counts (interp) 0.74x; job CPU 5206 to 3860 s; final rules 1660 to 1904, those with `shr1` 93 to 350; peak working
  set per process 437-452 MB, unchanged. 0 of 20 arms failed. Making it the only rule prover is parked on cost
  (`PARKED.md`, "The every-input proof as the only rule prover").
  - *The routes ablated (2026-11-22; `ABLATE=routes`, e736c2d; run `2026-11-22-routes-ablation`, its gate
    `2026-11-22-abl-routes`, untimed, 4 arms at a time).* With the routes off, a rule of at most 12 input bits is proved over
    every input and any other is refused. Salt 2: M 153 to 154, held-out M 1668 to 1657, job CPU 280 to 527 s (+88%),
    work counts walk +17%, match +12%, op +12%, the rules different in all 3 loops; salt 3 (stopped before its held-out
    check) job CPU 223 to 363 s (+63%). The driver stops at the first M rise, here one law on one salt, so the M side rests
    on one salt; the cost does not: the every-input proof nearly doubles mining CPU, as the 0.4 s against 87 ms estimate
    said. Salt 1 failed in both arms: a mining thread could not spawn (OS error 1455, "the paging file is too small"),
    because the gate's run had the wrapper's default 12 GB cap (peak 12643 MB) for four arms of 4-6 GB each, and a job
    object at its limit fails an allocation with that error; the driver now runs 3 arms under a 24 GB cap. What the routes add is the rules over four variables (16 input bits, past
    `EVERY_INPUT_BITS`): on salt 2 arm A chose 22 of them and B none, and all 19 of B's rollbacks (25 failed lazy proofs
    against 0 in A) are winners over four variables, so the extra CPU is the every-input proofs plus the rounds rescored after
    each rollback. Held-out M did not suffer from their loss (1668 to 1657). The routes stay.
  - *What it leaves unproved, and what false rules cost (2026-10-26, from the same run's mine logs and the admission
    test).* Lazy proofs of winners over the 60 mines: arm A 1664 proved and 1119 failed (554 rollbacks), arm B 1890
    proved and 2 failed (2 rollbacks), so the fallback also removes nearly all rollbacks. Both of B's failures are
    over four variables (16 input bits, past the cap): `sub(shr1(xor(x, y), 0), sub(z, u)) -> sub(u, sub(z,
    xor(shr1(y, 0), shr1(x, 0))))`, true, and `and(sub(or(x, or(y, z)), u), u) -> and(sub(or(y, or(and(u, x), z)),
    u), u)`, false at width 4 (336 of 65536 inputs, for example x 2, y 0, z 0, u 5) yet past the screen. So `shr1`
    rules past 12 bits cost one winner in 60 mines here. Rival proofs (`best_rival`, logged since b302e25; run
    `2026-10-26-rivallog-ab`, an A/A against ab6f4a7, rules the same in 30 of 30 loops): 64 proved and none failed
    over the 60 mines, under 0.05 s a mine. Of the 331 distinct winners whose proofs failed in either arm, 330 are
    true at width 4 (every one with `shr1`, 4 over four variables) and one is false, the rule above: a replica of the
    screen (`ValueMemo::screen`'s 204 inputs at widths 1-4; script `scr.py` in the rivallog run folder) passes it.
    With 0.51% of the width-4 inputs wrong, 202 random tuples miss it with probability about 0.995^202, 35%; pool
    candidates (up to three variables) are checked on every input (`ValueMemo::exhaustive`), cross-side candidates
    over three or four variables only on the screen. One false winner in about 4700 proofs costs one rollback. False rules are cheap to refuse: `rule_admission_refuses_wrong_rules` (465 false rules, at most four
    variables at widths 3 and 4) takes 0.18 s with the fallback and 0.00 s without (`EVERY_INPUT_BITS` 0), about
    0.4 ms each. The other callers of `prove_rule` (`rewrite/join.rs` `LawKind::Rule`, `search.rs`'s benches and tests)
    prove rules known to hold.

  - *What a rollback costs (2026-10-31, from logs already on disk, no code; `docs/runs/2026-10-31/scripts/rollback_cost.awk`).*
    Over the 3850 mine logs under `claude-runs\tatic` newer than 2026-10-28: 324 (8.4%) have a rollback, 391 rollbacks in
    all. Replaying the log's round lines, a rollback to round r voids the rounds r.. played so far, 3.9 rounds on average
    (1510 in all), 315 s of 70516 s of round time (scoring plus rule-set evaluation): 0.45%, about 0.8 s a rollback. The
    mine is 44% of a sweep's samples, so a rollback is under 0.2% of a sweep, and the 5.4% failure rate across all eras
    (48379 of 902050 lazy proofs) is probably mostly the old arms without the fallback (inference; the per-era split was not run). Left out: the failing proof's own time and the
    speculative proof threads' contention with scoring. The instrumented sweep is not worth running.
### Held-out M and transfer for v0.5 (2026-10-26)
- **What held-out M is made of now (run `2026-10-26-held-now`, about 2 min; `held_now.sh` in its folder, the
  2026-10-25 probe's script on arm B of `2026-10-26-everyinput-ab`).** Salts 1-3, loops 1-3, every band; each
  check's M equals the gate's `held_bands.txt`. Against the same probe on the 2026-10-24 baseline ("Where a loop's
  definitions should come from", above), per band 11/13/15/17: laws left to a whole-term machine proof 432/1286/1614/2165
  to 385/1193/1421/1975 (-9.5% in all), laws not proved 234/631/666/675 to 93/399/451/483 (-35%). So 78% of held-out M
  (4974 of 6400) is now machine-proved laws, 62 of them with `shr1`: the mined rules' reach on laws without `shr1`,
  not a prover, is most of what is left. The probe's sources (1) and (2) predate this split; the size-cap probes
  above (pool, cross-side caps) measured loop stragglers, not held-out laws.
  The laws not proved (run `2026-10-26-unproved-kinds`, seconds; `unproved_kinds.py` in its folder, classing the
  straggler lines of `2026-10-26-held-oracle`, below, by why `machine_fallback` fails): 1424 of the 1426 keep `shr1` in
  their normal form, each beside `add` or `sub`, so `Machine::parse` refuses them; the other 2 (band 17, `shl1` over
  sums, 4 and 7 and 5 and 8 carries) fail the carry-encoding search, and none is over the carry cap. They are 251
  distinct laws (17/69/75/90 per band, 85 of them unproved in all 9 loops) of the held-out files' 1302 laws with `shr1`
  (265/347/354/336). A prover that knows `shr1` would turn them into machine-proved laws and leave M as it is, since M
  counts both; only rules that settle them lower it.
- **What the loops see of the held-out laws (run `2026-10-26-held-overlap`, 12 min; `overlap.sh` in its folder, test
  `probe_held_overlap` in `deepextras.patch`, `2026-10-26-deepextras-exes`, reverted).** Per salt 1-10, the 900 laws
  the loops serve (phases 1-3, the first 300 each) and the 1650 the extras are drawn from (phase 0), against each
  held-out band. Exact copies are rare: on salts 2-10 the served laws hold 29 band-11 and 13 band-13 held-out laws in
  all (none of 15 or 17), about 3 per band and salt; the extras' source 0-14 per salt, again only in bands 11 and 13.
  Twins (the same twin key: renamed, children made canonical) are not rare: 38-85 served laws per band and salt are
  twins of a held-out law, 2467 of the 9000 served over the ten salts (27%), salt 1 as much as the others (its exact
  copies were dropped, its twins not), and every band has them, 17 included (38-56 per salt); 71-165 per band and salt
  of the extras' source. Counted per loop law, not per distinct held-out law. Both arms of an A/B see the same laws,
  so a gate's difference stands; the absolute held-out M and frontier include laws whose twin the loops served.
  (PARKED, "Drop the served laws' twins from the held-out set".)
- **Rules mined on the held-out laws themselves (run `2026-10-26-held-oracle`, 51 min; `oracle.sh` in its folder).**
  For the same 9 loops and every band, the miner as the loop runs it (`RULEMINER_FAST=1`) on the whole held-out band
  file with the loop's final rules as base; its stragglers are exactly each loop's held-out M (478/1592/1872/2458).
  Covered in-sample, per band 11/13/15/17: .98/.73/.61/.50, with 401/938/872/775 rules of which 338/782/710/567 fix
  at most one law when chosen. Uncovered with `shr1`: 8/175/201/213. Bands 13-17 hit the candidate cap (400) in all 27
  mines, which the loops' own mines never reach, so those shares are lower bounds. On one band-17 mine (salt 1, loop 1;
  `xcap-b17` in the folder, `xsize.patch` in `2026-10-26-xcaps-exes`, reverted): with the candidate cap lifted, 174 of
  272 at the cross-side cap of 13 nodes (536 candidates) and 246 at 17 (954); either way the laws fixed by rules that
  fix at least two are about the same (119 and 113), and the rest of cap 17's gain is 139 rules that fix one law each
  (61 at cap 13), 67 of them with a left side over 13 nodes. So larger size caps, the only reach an abbreviation can add, buy one-law rules here;
  whether those carry to unseen laws is the next bullet.
- **They do not transfer (run `2026-10-26-xfer-split`, 30 min; `xfer_split.sh` in its folder).** Salts 1-3, loop 1,
  bands 13/15/17: each held-out band file split into its odd and even laws, each half mined (as above, no candidate cap,
  X.exe at cross-side caps 13 and 17) and M checked on both halves. Summed over the 18 mines per cap (base M 1951 per
  side), the mined half's M falls to 652 at cap 13 and 219 at cap 17, but the other half's to 1614 and 1610: the same
  transfer (337 and 341, 17%; per band 64/116/157 and 71/122/148). Of that, the rules that fixed at least two laws when
  chosen carry 246 and 231. Cap 17's extra 433 in-sample points are one-law rules that fit their own laws only, so a
  definition that relieves the size caps would not lower held-out M; what transfers is the multi-law rules, which cap 13
  already reaches. Mining on half the held-out laws lowers the other half's M by 17%, rules the loops' own mines (on the
  laws they serve) do not find.
- **Fresh laws of the held-out sizes do as well (run `2026-10-26-fresh-transfer`, 12.5 min; `fresh.sh` in its folder,
  `F.exe` and `fresh.patch` in `2026-10-26-fresh-exes`, reverted).** The first v0.5 probe: is the split's 17% closeness
  to the held-out files, or what any laws of those sizes teach? 500 laws per band 13/15/17 from the stream sequence at
  another salt (8888888, each band's own growths as its held file), minus salt 1's served laws and the held files' own
  (148/12/0 dropped), mined as in the split (loop 1 of salts 1-3, its rules as base, no candidate cap, cross-side cap 13).
  Held-out M on the whole band files falls 521/619/811 to 463/469/598: -11%/-24%/-26%, -22% in all (1951 to 1530),
  against the split's 17% at the same cap. So the loops miss these rules because they never serve laws this large,
  not because the rules fit the held-out files: band 13, inside the loops' sizes, gains least. In-sample the mines
  cover 61-96% of their stragglers (b13 about 95%, b17 about 64%), at 51-83 rules each, 7-18 of them fixing two laws or
  more when chosen.
  - *Dose* (run `2026-10-26-fresh-dose`, 3 min; `dose.sh` in its folder): the first 100 and 250 of the same fresh laws
    per band, mined and checked the same way. Held-out M falls 6.4% at 100 laws per band, 12.7% at 250 and 21.6% at
    500 (1951 to 1827, 1703, 1530; per band 13/15/17: 3/12/4%, 5/19/13%, 11/24/26%), about 0.7 of M per mined rule at
    every dose (166, 347, 620 rules), so the gain has not levelled off by 500. Mining cost grows faster than the laws:
    summed over the three loops, 38 s at 100 laws per band, 136 s at 250, 546 s at 500 (band 17: 15, 72, 325 s).
  - *Chained batches* (run `2026-10-26-fresh-chain`, 10 min; `chain.sh` in its folder): 1000 fresh laws per band
    (its first 500 byte-identical to the 500 above) cut into four batches of 250, each mined with the loop's rules plus
    the earlier batches' as base, as a loop would. Held-out M after each batch: 1951 to 1703, 1543, 1454, 1411 (-12.7%,
    -20.9%, -25.5%, -27.7%); the batches gain 248, 160, 89, 43 at 347, 316, 215, 227 rules, so the gain per rule falls
    from 0.7 to 0.2 by the fourth. Two chained batches match one 500-law mine (1543 against 1530) at 231 s of mining
    against 546. Per band after the four batches: 13 521 to 392 (-25%, still falling: 437, 413, 392), 15 619 to 423
    (-32%), 17 811 to 596 (-27%, flat after the second batch: 617, 598, 596). So about 500-750 large laws per band take
    most of what this miner learns from them, in batches of 250 at 22-43 s of mining per loop and batch (all three bands).
  - *As the loop's extras* (run `2026-10-26-bigextras-ab`, gate salts 1-3, 24 min; `bigextras.patch` and `X.exe` in
    `2026-10-26-bigextras-exes`, reverted; A is `R.exe` from the arm cache): the first prototype of v0.5's loop change.
    The extras' source became the first 1650 laws of bands 13/15/17 of the sequence at 4 growths, minus every held-out
    law (salt 1: 427/653/570 per band, 108 held-out laws dropped), in place of phase 0 of the loops' 2-growth sequence;
    slices and share unchanged (salt 1 loop 1: L 1266, n 202). Held-out M 6400 to 6087 (-4.9%; per salt -6.5%, -2.1%,
    -6.1%), loop M 477 to 463, rules 580 to 674. Per 1000 laws by band: 11 53.1 to 61.6 (worse: the small extras it
    replaced taught band 11), 13 177.1 to 171.5, 15 208.6 to 191.8, 17 274.8 to 253.7; bands 13-17 -6.6%, about what
    the dose probe gave 100 laws per band (-6.4%), so the gain is the dose's, not lost to mixing with the batches. Cost:
    job CPU 1245 to 2841 s, peak process 1.5 to 3.3 GB; the 4-growth sequence took 256-401 s per sweep (three B arms
    at once, 64-70% other load) and the loops' wall about doubled (424 to 805 s summed). By the work counts (WORK lines,
    summed over the salts), the driver's `interp` (building both sequences) went 43.9 to 124.5 G and the mines' 31.2 to
    52.6 G, their walk, match and op 2.1-2.7x: the 4-growth build is about 80% of the added `interp`, and the mines'
    rewriting work more than doubled with 202 large extras per loop.
  - *At every size, and at three times the count* (runs `2026-10-26-deep-ab` and `2026-10-26-deep3-ab`, gate salts
    1-3, run at once, 27 and 35 min; `deepextras.patch`, `D.exe` and `D3.exe` with `PROBE_EXTRAS=4950` in
    `2026-10-26-deepextras-exes`, reverted): the extras' source became the first laws of the 4-growth sequence at every
    size, minus every held-out law and its twins (181-188 dropped per 1650, 541-556 per 4950). At 1650 (sizes up to 11,
    13, 15, 17 about 250/360/530/510; L about 1170, n 186-191 per loop) held-out M 6400 to 6112 (-4.5%), loop M 477 to
    467, band 11 still 53.1 to 61.3: the old extras' small laws are not replaced by a sixth of the count. At 4950 (n
    635-639 per loop) held-out M 6400 to 5167 (-19.3%; per salt -18.7%, -19.8%, -19.3%), loop M 477 to 439 (-8.0%),
    rules 580 to 1104, and every band lower or level: per 1000 laws 11 53.1 to 54.4, 13 177.1 to 147.4, 15 208.6 to
    162.2, 17 274.8 to 212.1. Cost at 4950: job CPU 1245 to 7802 s (6.3x; 2660 s at 1650), work `interp` 3.1x and
    walk, match and op 11-14x: the mines' rewriting work, not the sequence, now dominates.
  - *Count and slicing* (runs `2026-10-27-xgrid-s1650`, `-s3300`, `-s4950`, `-f4950h`, `-f4950`, `-s9900`,
    `-f9900h2`, gate salts
    1-3, one after another, 11-79 min each; `xgrid.patch`, base `R.exe` at 8482070 and one exe per arm with its
    `.exe.env`, in `2026-10-27-xgrid-exes`, reverted; all sweep profile, so CPU is not comparable to the bullet above).
    The deep source as above, at four counts, and a second slicing: `PROBE_SLICES=fresh` gives each of a loop's two
    mines its own disjoint n laws, where `extra_slices` gives both the same n. Base held-out M 6400, loop M 477, job CPU
    589 s, work walk/match/op 1.53/4.77/1.06 G.

    | Arm | Laws per mine (distinct per loop) | Held-out M | Loop M | Job CPU | walk / match / op (G) |
    |---|---|---|---|---|---|
    | shared 1650 | ~190 (~190) | 6112 (-4.5%) | 467 | 1325 s | 2.94 / 10.34 / 2.54 |
    | shared 3300 | 399 (399) | 5564 (-13.1%) | 460 | 4355 s | 9.11 / 35.07 / 7.97 |
    | fresh 4950, f 0.08 | 319 (638) | 5291 (-17.3%) | 438 | 3103 s | 7.02 / 28.10 / 6.33 |
    | shared 4950 | 638 (638) | 5167 (-19.3%) | 439 | 6167 s | 16.97 / 67.92 / 14.57 |
    | fresh 4950, f 0.16 | 638 (1276) | 4885 (-23.7%) | 432 | 8897 s | 18.39 / 76.75 / 15.85 |
    | fresh 9900, f 0.08 | 688 (1375) | 4690 (-26.7%) | 431 | 8870 s | 20.10 / 87.25 / 17.53 |
    | shared 9900 | 1375 (1375) | 4567 (-28.6%) | 419 | 21388 s | 42.0 / 186.7 / 38.6 |

    Shared 4950 and 1650 reproduce the bullet above exactly (held-out M and walk), so the port is faithful. Distinct
    laws per loop drive held-out M more than laws per mine: fresh at f 0.08 gets 90% of shared 4950's gain at half
    its CPU, and fresh at 9900, f 0.08 gets 93% of shared 9900's gain (same 1375 distinct laws) at 41% of its CPU and
    45-48% of its work. Halving the laws per mine at equal distinct laws costs 2.4-2.7% of held-out M at both counts
    (5291 against 5167, 4690 against 4567; at 9900 worse on every salt, by 21-77). Fresh at 9900, f 0.08 against
    fresh at 4950, f 0.16 (about the same laws per mine and CPU, work 9-14% higher): 4690 against 4885, inside the
    arm noise below; the pool is not a variable of its own, since the source is a prefix of the sequence and the
    slices are taken from its start, so arms with equal n mine the same laws. Shared 3300 is dominated by fresh 4950, f 0.08, and fresh 4950, f 0.16 nearly so
    by fresh 9900, f 0.08; the rest form the front. Gains keep coming with count (no plateau by 9900, where 1082 held-out laws or
    twins were dropped from L 8598). Fit over the seven arms (2026-10-28, from the run folders): an arm is set by its
    slicing and n; held-out M follows distinct laws per loop d, M = 9833 - 712 ln d (R2 0.975), and fresh slicing
    adds about +124-154 at equal d; along the fresh line M = 9761 - 769 ln n, with no knee: each halving of n costs
    about 530 M (8% of the base, 31% of fresh 9900's gain). Walk is linear in n above about 300 for the fresh
    arms, -4.28 + 0.0355 n G (mine 0, from no rules, -1.85 + 0.0244 n; mine 1 40% of that per law); the shared
    arms' extra cost is mine 1 re-reading mine 0's laws. Per-loop noise is about 33 M, so one 9-loop arm sum has
    about 100 M. Of a mine's search time 99% is join searches that fail, most reaching the 1000-term visit budget.
    Per 1000 laws, bands 11/13/15/17: shared 4950 54.4/147.4/162.2/212.1, fresh f 0.08
    53.9/150.6/165.6/219.8, fresh f 0.16 52.8/136.2/152.7/202.9, fresh 9900, f 0.08 46.6/129.8/148.3/198.2, shared
    9900 47.9/127.2/142.3/191.7: band 11 falls below the base's 53.1 only with 1276 or more distinct laws per loop.
    Peak process 5.1-6.7 GB (the 4-growth sequence built on 4 threads). The probe exes read the held-out files from
    the worktree path compiled into them: run `2026-10-27-xgrid-f9900h` failed at once on every salt after that
    worktree was removed, and `-f9900h2` is its rerun.
    - *No floor in reach of these seven arms (z1, 2026-11-22; `docs/runs/2026-11-22/scripts/count_floor_fit.py`,
      no run).* Against the log law (M = 10165 - 772 ln d + 155 for fresh slicing, chi2 1.29 on 4 degrees of freedom
      at an arm noise of 100), a model that levels off, M = M_inf + A d^-p, fits no better (best chi2 1.32 with M_inf
      far below 0), and any floor from below 0 up to about 3650 fits within 95% (delta chi2 3.84); a floor of 4000 or
      more is excluded. So the arms leave at least about 900 held-out M below shared 9900's 4567 unexplained by a
      floor. The arms that would tell the two apart: at d 5504 (fresh n 2752) the log law predicts 3512 on the shared
      line, a floor of 3500 predicts 4152, a gap of 640 against a two-arm noise of 140; at d 2752 the gap is 326.
      The eighth arm, next, ran on the fresh line and finds the floor.
    - *A floor, at four times the extras (b1, 2026-11-23; runs `2026-11-23-floor4x-s1b`, `-floor4x-s23` and
      `-floor4x-fix-s13`, gate salts 1-3 against `R.exe`; `docs/runs/2026-11-23/scripts/floor4x.sh`, `floor_test.py`).*
      Fresh slicing, f 0.08, 39600 extras: n 2914-2919 per mine, d about 5828. Held-out M 4322 (by salt 1417, 1416,
      1489) against R's 6400 (2037, 2133, 2230), loop M 406 against 477. Of z1's fits, the log law predicts 3623, so the
      arm sits 699 above it, 4.9 two-arm sigma; a floor of 3500 predicts 4263 (+59) and one of 3650 predicts 4303
      (+19). Refitted with all eight arms, the log law goes to chi2 20.4 on 5 degrees of freedom (from 1.29 on 4), and
      the levelling model fits at chi2 4.64 on 4 with M_inf 3400 on the shared line (exponent p 0.40; any M_inf from 1800 to
      4000 within 95%), the fresh line 155 above it. So held-out M levels off as the extras grow: the best fit's fresh
      floor, 3555, is 44% below R, where fresh 9900's 4690 is 27% below and this arm's 4322 is 32% below. The cost is
      about 50 times R's job CPU per salt (11150-11900 s against 186-235 s on the fixed build).
      The arm ran on the 2026-10-27 exes (8482070), which predate the `embeds` fix (a5cb874 and 9c09edf; "A join
      budget for the mines alone"), and hit that hang. Salt 2's two slowest mine rounds took 6674 s and 10141 s with
      ordinary work counts; salt 3 stalled 12 h in one round, one thread busy and the other scoring workers idle.
      40 stack samples of that thread (`stack_sample.ps1` of 2026-10-28, no PDB) all fell in one function that
      calls itself from four sites, as `embeds` does, about 400 frames deep. Salts 1 and 3 were rerun on 8482070 with
      xgrid.patch and both fix commits, built on nightly 2026-11-10 (`floor4x_build.sh`, exe `F39600hfix.exe`):
      salt 1 gives the old build's rules, held-out lines and bands exactly, and salt 3 finished in 36 min.
      The earlier arms on the same exes show no such hang (e4, 2026-11-23): within each of the 2026-10-27 xgrid arms
      B's job CPU varies at most 23% across salts, and the ladder's per-loop mine seconds (fresh 9900, f 0.08) stay in
      166-622 s. Salt 1 took 18% less job CPU on the fixed build (11900 s against 14432) with the same rules; the
      nightly changed too, so that share is not attributed to `embeds`.
      A nearer arm would not narrow the floor (e3, 2026-11-23, from the eight-arm fits): at 19800 extras (d about
      2900) floors of 1800 and 4000 predict fresh M 4448 and 4545, 0.7 two-arm sigma apart; at 59400 and 79200, 2.6
      and 3.1. Only a farther arm discriminates, and its job CPU grows about linearly with the extras.
    - *Where the farther arm's time goes (i1, l1, 2026-11-23/24; runs `2026-11-23-floor8x-r2`, `-floor8x-sample`,
      `2026-11-24-floor8x-build-lt2`; `docs/runs/2026-11-23/scripts/floor8x_sample.sh`, `floor8x_hot.py`).* The
      79200-extras arm (fresh, f 0.08, d about 11660) at the mines' budget of 1000, on the 8482070 build with the
      `embeds` fix and main's stack-floor fix 94ad5f4 ported (`docs/runs/2026-11-23/patches/floor8x-stack-floor.patch`),
      was stopped in salt 1's B arm by a guard on free commit (`floor8x_guard.sh`, at 1.8 GB free; the arm's job had
      reached 10.4 GB, other sessions most of the rest). A 30 s system-wide xperf sample of its two lanes, taken in
      place (275k samples, about 8 cores), named through a rebuild with line tables whose functions were matched to the
      traced exe's by `.pdata` size alignment (9226 of 9306; 3-4% of samples in unmatched ones): 92% inclusive in
      `score_laws` and `rewrite_plan`, 85% in `prove_eq`, 73% in `join_search` (55% in `join_walk`), the leaves the
      join's own (`eq` 9%, `match_in` 8%, `Cells::find` 6%, `subst_sig` 5%). So the extras' cost is the mines' failed
      joins, as in "A join budget for the mines alone", and the ladder was rerun at main's mine budget of 100 (m1, run
      `2026-11-24-ladder100`) rather than at 1000.
    - *The floor holds at the mines' budget of 100 (m1, 2026-11-24; run `2026-11-24-ladder100`, gate salts 1-3 against
      `R.exe`, 1 h 44 min; `docs/runs/2026-11-23/scripts/ladder100.sh`, `ladder100_fit.py`).* All nine arms rerun on one
      exe, the floor build with main's 448782f ported (`docs/runs/2026-11-23/patches/ladder100-mine-join-visit.patch`),
      each with its old arm settings; R is unchanged (held-out M 6400). A check arm at `MINE_JOIN_VISIT=1000` gave
      xgrid-s1650's salt 1 exactly in held-out M (1900), loop M (155) and work counts (job CPU 403 s against 454). Held-out M by arm, budget 1000 then
      100: shared 1650 6112, 5943; shared 3300 5564, 5366; fresh 4950 f 0.08 5291, 5180; shared 4950 5167, 4998; fresh
      4950 f 0.16 4885, 4579; fresh 9900 f 0.08 4690, 4408; shared 9900 4567, 4435; fresh 39600 4322, 4094; fresh
      79200 (none), 3965. So the smaller budget lowers every arm, by 111-306 (mean 199, against a two-arm noise of 141),
      and costs far less: the 39600 arm's B took 2870 s of job CPU over three salts against 11150-11900 s per salt, the
      79200 arm 6037 s (peak job 10.0 GB). The d values are the budget-1000 arms' (the extras generator sets them, not
      the mines), and the arm noise of 100 is assumed to carry over. Fitted to the eight arms short of 79200, the log
      law predicts 3400 for it and the arm sits 565 above, 4.0 two-arm sigma; floors of 3400-3650 predict it within
      0.4 sigma, one of 2000 is 2.3 sigma off and one of 0 3.1. With all nine arms the log law is at chi2 38.0 on 6
      degrees of freedom and the levelling model at 7.90 on 5, M_inf 3400 on the shared line (exponent p 0.44; consistent
      2700-3800, from 1800-4000 at budget 1000), the fresh line 91 above it. So held-out M levels off: the fresh
      floor, 3491, is 45% below R (3555 and 44% at budget 1000), and the budget of 100 moves the arms down without
      moving the floor.
      Below 100 the gain stops (o2, run `2026-11-24-ladder100-b30`, `ladder100.sh` with `ARMS=F9900h@30`): fresh
      9900, f 0.08, at a mine budget of 30 gives held-out M 4556 (by salt 1577, 1430, 1549) against 4408 at 100 and
      4690 at 1000, 148 worse than at 100 (1.0 two-arm sigma) for 26% less job CPU (768 s against 1039). R's arm,
      rerun rather than reused, repeated exactly (held-out M 6400, loop M 477). So of the three budgets 100 is best,
      and one arm cannot place the optimum between 30 and 1000 more closely. The worktree behind these runs was then
      removed; `docs/runs/2026-11-23/patches/ladder100-worktree.patch` is its whole tree on 8482070.
    - *What the floor is made of (q1-q3, 2026-11-24; runs `2026-11-24-q1-floor-parts`, `-q2-join-visit-20000`,
      `-q2-join-visit-100000`, `-q3-leave`, `-q3-bool`; `docs/runs/2026-11-24/scripts/floor_parts.sh`, `floor_parts.py`,
      `rules_ablate.sh`).* The held-out check alone, rerun on the saved rules of every arm of `2026-11-24-ladder100`
      and of R, with an exe of the same tree plus a `NOTPROVED <law>` print (`CHK.exe`, run `2026-11-24-q1-chk-build`, tree `docs/runs/2026-11-24/patches/chk-worktree.patch`;
      the worktree was re-created from the patch above), reproduces all ten held-out M totals exactly. Each part's noise
      comes from the salt sums (the whole M's is 110, against the 100 assumed). Three findings:
      - *Both parts level off.* Held-out M is laws proved only with a whole-term machine proof plus laws not proved, and
        the second is `shr1` laws all but a few (R 1424 of 1426, the 79200 arm 855 of 865; see "A third of the gate's
        M is `shr1` laws nothing proves"). R against the 79200 arm: machine 4974 against 3100, not proved 1426 against
        865. Fitted alone, the machine part has its floor at 2700 (54% of R's part; consistent 1860-3060, log law chi2
        21.6 on 6 against 6.7 on 5), the not-proved part at 670 (47%; 130-850). Their sum is the whole M's floor
        (3400, consistent 2620-3820). So the floor is not one part's: the mined rules bring the `shr1` laws the machine
        cannot prove into reach about as far as they free the others. Band 11 barely moves: R 478, the smallest
        arm 578 and the largest 453, floor 420 (88% of R). Bands 13-17 hold the gain (floor 49% of R).
      - *The check's join budget moves every arm, and the floor with them.* At `JOIN_VISIT` 20000 (the check alone; the
        mines' rules unchanged) every arm falls 24-31% and no law gets harder: R 6400 to 4568, the 79200 arm 3965 to
        2800. Join terms reached go from 55 M to 428 M, at the same wall time (7 min for 360 checks; start-up bound).
        The levelling fit holds (log law chi2 44.3 on 6, floor 9.1 on 5), with the floor at 2360 (1900-2720), still
        52% of R. At 100000 (R and the 79200 arm) M is 4300 and 2647, so the budget's own gain levels off too. The
        79200 arm stays at 0.62, 0.61 and 0.62 of R at 1000, 20000 and 100000: the extras take off the same share of
        whatever the check leaves. The not-proved part falls as well (R 1426, 1020, 964), as the join closes more `shr1`
        laws.
      - *The pure-boolean regression does not come from rules that fire on pure-boolean terms.* Of the 221 held-out
        laws with only and/or/xor, R misses 129 over nine loops and the arms 204-466, per loop in two modes: the 79200
        arm misses 58-68 in six loops and 0 in three, R 6-12 in eight and 53 in one. Dropping the rules whose left side
        is pure boolean and whose right side has arithmetic (`leave`, 4 of R's rules over nine loops, 38 of the 79200
        arm's) moves R's and the 79200 arm's pure-boolean misses by 3 and 0 (the other arms' by 19 at most) and raises
        every arm's M by 22-151. Dropping every rule with a pure-boolean left side (`bool`, 60 and 400 rules) lowers the 79200 arm's pure-boolean misses only to 284, with
        the bad loops still at 47-48 each, and raises M by 555 (R) and 1632 (the 79200 arm). Those rules earn their
        place; the bimodal loss has another cause, found in the next bullet.
      - *One rule carries the pure-boolean laws (r2, runs `2026-11-24-r2-bool-bisect2`, `-r2-bool-harm2`,
        `-r2-bool-help2`, `-r2-bool-helpr2`; `docs/runs/2026-11-24/scripts/bool_bisect.py`, a ddmin over one loop's
        rules on the 221 laws alone).* Every one of the 221 laws has a `-1` (a not). With no rules the check misses 48 of
        them. In a good loop of the 79200 arm (salt 2 loop 1, 191 rules, 0 missed) a single rule,
        `sub(-1, xor(x, y)) -> xor(xor(x, -1), y)`, proves all 221 alone, and without it the loop misses 61. A bad loop
        (salt 1 loop 1, 178 rules, 66 missed) lacks it; given it, the loop misses 19, and 0 once
        `xor(x, xor(-1, y)) -> xor(-1, xor(x, y))` is also dropped (that rule alone misses 99: it moves the not the
        other way). R's loop (55 rules, 9 missed) has two larger rules of the same kind, `sub(-1, xor(x, ...))` to a
        `xor` with the not moved inward, and misses 28-29 without either and 48 without both. The rule that carries
        them has `sub` on its left side, so `bool` above kept it. So the bimodal loss is whether a loop mined one
        not-moving rule in the right direction; the miner's draw decides it.
      - *Band 11 is held by the same loss (r3, `docs/runs/2026-11-24/scripts/band11_shapes.py` on the q1 outputs).* Of
        the 165 band-11 laws missed anywhere, 14 are missed in all nine loops of all ten arms (126 misses per arm, 26%
        of R's 478: 11 needing a machine proof with `sub` and `or` mixed, 3 unproved `shr1` laws). The other 151 vary by
        loop. On those, R against the 79200 arm: mixed 184 against 118, arithmetic 57 against 28, `shr1` 74 against 40,
        pure boolean 37 against 141. Without the pure-boolean part the 79200 arm would sit 27% under R in band 11
        (bands 13-17: 41% under). The class table's size cap (9) does not bound the rules: R and the arms up to 9900
        extras mine sides up to size 13 (operators plus leaves), the 39600 and 79200 arms up to 11; the 14 always-missed
        laws are the table's (next bullet but one).
      - *Two spellings of not are the seam (s1 survey, 2026-11-24; runs `2026-11-24-s1-ablate-notsub`, `-s1-flip`;
        `docs/runs/2026-11-24/scripts/parts_ab.py`).* The class table spells a not `xor(t, -1)` (its representative of
        `sub(-1, x)`), but past the table's size the built-in rules `notsub` and `notsubl` rewrite `xor(t, -1)` and
        `xor(-1, t)` to `sub(-1, t)`, which the truth-table step and the join's `eq_truth` read as an opaque atom
        (`rewrite/rewriter.rs#abstract_atoms`). The rule r2 found bridges the two spellings, and the rule order gives the
        miner no preference between the not's positions inside a `xor` (`rewrite/rules.rs#tie_greater`), so whether a loop
        mines it is a race of gains. With no rules the 48 misses stay at `JOIN_VISIT` 20000, and with `notsub` and `notsubl`
        ablated they fall to 0. On every band of R and the 79200 arm (the check alone, mines unchanged): ablating both
        takes pure-boolean misses to 0 (R 129, the 79200 arm 382) but raises R's other laws from 4785 to 5303 (M 6751
        against 6400; the arm 3552 against 3965). Ablating both and adding the one rule `sub(-1, x) -> xor(x, -1)` (the
        table's direction at every size) lowers every part in both: R 6193, the arm 3559 (0.57 of R, from 0.62), band 11
        438 and 311, pure boolean 0 in both, no band higher.
      - *A table to size 11 takes band 11 almost whole (s3, runs `2026-11-24-s3-table11-probe2`, `-s3-table11-band11`;
        `docs/runs/2026-11-24/scripts/table11.sh`; exe `CHK11.exe`, `CHK.exe`'s tree plus
        `docs/runs/2026-11-24/patches/table11-classes.patch`: `SIZE` 11 on the size-9 key, safe since every replacement
        is proved).* Of the 14 always-missed laws it proves 11 with no rules; the 3 left are `shr1` laws nothing proves.
        On all of band 11: no rules 238 to 44, R's nine loops 478 to 91, the 79200 arm's 453 to 62. A check takes about
        30 s and 4.9 GB of commit (against about 2 s). Band 11's laws are one growth past the size-9 table
        (`classes.rs#held_levels`), so a size-11 table holds most of them by construction. Bands 13-17, two growths and
        more past the table, fall about as far (u1, run `2026-11-24-u1-table11-bands`, the same exes, rules and script):
        misses summed over the nine loops, bands 13 / 15 / 17, R 1592 / 1872 / 2458 to 435 / 558 / 887, the 79200 arm
        998 / 1076 / 1438 to 263 / 354 / 500, no rules 307 / 364 / 396 to 106 / 123 / 163 (60-74% lower everywhere). The
        extras keep their share under the larger table (the arm against R over bands 13-17: 0.59 at size 9, 0.59 at 11),
        so the two levers compose rather than overlap.
        In the loops' serving too (v1, gate `2026-11-24-v1-table11-serving2`, salts 1-3, main 8130fd6's `b.exe` of
        `2026-11-24-t1-exes` against `b11.exe` of `2026-11-24-v1-exes`, `docs/runs/2026-11-24/patches/table11-main.patch`):
        held-out M 3495 to 1002 (-71%, every salt), band 11's M per arm 36.9 to 5.1, job CPU 452 to 802 s, wall 106 to
        375 s, peak process 3.3 to 7.8 GB (arms need `streams_ab.sh`'s `ARM_MB=16384`). Loop M rises 345 to 491, which is
        not a cost: the streams drop every law the table closes (`streams.rs#stream_sequence`), so a size-11 table serves
        the loops other, larger laws (batch 0 differs; mean text 107 against 92 characters), while the held-out files
        stay on the size-9 key.
        A key learned at size 11 does not converge in `regenerate_key`'s 30 rounds (b1, run `2026-11-25-b1-key11-2`,
        6f590a9 with `table11-main.patch` and the header at `{SIZE}`; 17 min, peak 10.7 GB). Refuted merges per 20000
        sampled fall 13045, 1440, 274, 117, 61 over rounds 0-4, then flatten at 4-18 from round 10 on (4 in rounds 28 and
        29), while the key grows from 8 to 761 inputs (the size-9 key has 432); most builds take 22-30 s from round 1 on
        (five rounds 34-71 s, during other sessions' load). The
        size-9 key at size 11 refutes 46 of 19982 sampled merges (0.23%, about rounds 5-6 of the relearning), with
        7963275 classes against 7973923 at round 29. The s3, u1 and v1 numbers above used that key. Since `verdict`
        proves every replacement, a false merge can cost a usable replacement but cannot count a law (inference; no
        rerun with a learned key).
      - *Why the 3 `shr1` laws stay unproved (v3, a research pass, read against the code; no build).* Each is true at
        every width checked exhaustively (1-8 or 1-10), each has a short proof by hand, and each needs a fact about
        `shr1` that no prover can state: (1) `x & (x + shr1 y) & shr1 z = x & shr1(z & (y + 2x))` needs `shr1(a +
        2b) = shr1 a + b` below the top bit, the top bit masked by the context's `shr1 z`; (2) `x | y | (z + shr1 -1)
        = x | y | (z + (x | shr1 -1))` needs `shr1 -1` to be ones below the top bit and zero at it (with a free atom in
        its place the law is false); (3) `shl1(shr1(x - y) - (x - z)) = shl1(shr1(y - x) - (y - z))` needs
        `shl1(shr1 u) = u & shl1 -1`. Every prover that takes carries refuses `shr1` (`machine.rs#Machine::parse`) or
        makes it a free atom (`classes.rs#verdict`'s atomize, `rewriter.rs#abstract_atoms`); the per-position prover
        takes no `add`; `laws.rs#shr_mask_eq` needs `shr1` at the root of a side. The table already merges the right
        terms (its `CLASS_UNUSABLE` lines for law 1 name the left side's inner node as the right side's representative),
        but `verdict` cannot prove the step; that is why size 11 does not help. In the s1 flip run's band 11 at size 11,
        all 121 `CLASS_UNUSABLE` lines and all 12 unproved laws have `shr1`. Three general mechanisms were weighed
        (a `shr1`-aware carry machine, a shift normal form, the table's replacement proved as a rule); the first
        was built (w1, below); its state and what stays parked are in `PARKED.md`, "A prover that knows what `shr1`
        means". Its size is bounded by the 2026-10-25 oracle (M 1718 to 1620; `docs/tier-cycle/`, "Even free `shr1`
        rules cut M by only 6%").
        A prototype of the first (w1, 2026-11-25, `docs/superpowers/spikes/2026-11-25-lagged-machine-spike.patch`, no
        proof; runs `2026-11-25-lagproto-census`, `-lagproto-b-4`, `-verif-*`) makes `shr1` a one-step lag: an extra input
        f marks the positions past the word, a latch holds it, a chain of delays on not-latch gives each lag's valid
        window, and each `shr1` and the root are masked by it. `moore_encoding` then decides all 3 laws (4-7 carries per
        side, lag 1) and all 121 band-11 `CLASS_UNUSABLE` pairs of `2026-11-24-s1-flip` (120 at lag 1, one at 2, at most
        9 carries, under the cap of 10), and refuses the 3 false controls, among them `shr1` four times `= 0`, true only to
        width 4; a Bools simulation matches `interp` on 2000 random `shr1` terms at widths 1-6. Mutating the end mask
        breaks the simulation but not the census, so the simulation is the guard for the masks.
        The first cut (c1, 2026-11-25; plan `docs/superpowers/plans/2026-11-25-lagged-machine.md`; run
        `2026-11-25-lag-ab`, `docs/runs/2026-11-25/scripts/lag_ab.sh`, main a03b66a against f228f5f) builds those
        machines in `machine/lag.rs#Pair`, with the latch an `lt` of zero against f. `tree_proof` proves the 3 laws,
        and the kernel accepts the proofs at widths 1, 2 and 4. A lagged side whose output is a bare variable bit outputs its
        eta-expansion, which conversion does not identify with the bit; the cut refused that pair, and g2 (2026-11-30) proves it by
        closing each such bit with `x = eta x` on its `GoodBool` witness (`machine/lag.rs#bare_bit`). With no mined rules (CHECK_FAST=1),
        held-out NOT PROVED falls from 80, 100, 104 and 97 to 6, 3, 12 and 18 at bands 11, 13, 15 and 17. Those laws become MACHINE, so missed
        holds: 212, 260 to 261, 289, and 329 to 331. Every newly MACHINE law has a `shr1`. The 1-2 extra misses read as an
        ordering effect: `machine_fallback` runs inside the rewriter, so a sub-pair the lag now proves counts as a fallback where
        main's later free route won (inference; main prints no per-law free line). On band 11 with CHECK_FAST=0, the
        kernel accepts all 994 proofs and 6 laws stay unproved. `ABLATE=shrmask` changes one law (band 15, missed 290
        against 289): `shr1(xor(-1, add(xor(x, -1), add(add(y, y), x))), 0) = shr1(xor(-1, add(add(-1, y), add(xor(-1, z),
        add(z, y)))), 0)`, whose operands differ only in bit 0 (`-2y` against `1 - 2y`). It stays proved either way: the mask
        law turns it into `A & M = B & M`, which the rewriter closes with no whole-term machine proof, while without it the
        lag proves the pair as one machine fallback, so M counts it (f1, read from the run's per-law lines). In the loops (salts 1-3, JOBS=2, untimed, other sessions at 43-55% load):
        - M goes from 345 to 346 and held-out M from 3495 to 3486;
        - work counts rise 0.8-1.3%;
        - job CPU goes from 489 to 550 s (+12%, every salt: +10%, +10% and +17%) and wall from 133 to 163 s. A samply
          profile of salt 1 per arm (f2; `%LOCALAPPDATA%\claude-runs\tatic\2026-11-25-lag-prof`, exes rebuilt with line
          tables at the same commits, all 3 processes covered, 26% machine load) did not reproduce a total: busy samples
          rose 1.7% in one profile pair and 18% in another, and main alone moved 25% between them. A count settles the
          total (g1; run `2026-11-25-lag-icount`, `docs/runs/2026-11-25/scripts/lag_icount.sh`, the same exes, A B A B
          pinned to one CPU): a salt-1 sweep retires 520.3 and 518.4 G instructions on main against 649.3 and 651.1 G on
          the lag, +25% (A/A 0.37% and 0.28%). The parent process is flat (129.2 and 127.8 G against 126.6 and 127.8 G);
          the two scoring workers carry it all (391 G against 523 G, +34%). The count says the lag does more work, not
          that the loops run 25% slower: the arms learn different rules at salt 1, and the timed +10% at that salt
          was taken at 43-55% machine load. The profile shares say where: proving the newly accepted `shr1` rules
          (`routed_rule` → `add_tree_law` → `tree_proof`) goes from 3.5% to 18.5% of the arm, which replaces main's
          kernel check of the same candidates by the old route (whose deepest stacks samply cuts at 256 frames) at a net
          of about +2 points; the kernel check itself is the same size in both (`Checker::check` 19.2k against 18.3k
          samples). The encoding search on lagged pairs during scoring (`machine_fallback` → `tree_encoding`, 0.1% to
          1.9%) adds about 1.8 points. With one process per loop (h1; run `2026-11-25-lag-icount-lanes3`, the same
          script at 3 lanes, A B): 525.8 G against 662.4 G (+26%). Each worker's loop, read from a log of
          worker pids (l4; `docs/runs/2026-11-25/patches/l4-worker-pid.patch` on both arms, run `2026-11-25-l2-l4-icount`,
          `docs/runs/2026-11-25/scripts/l2_l4_icount.sh`; 525.7 G against 657.7 G): loop 1 120.5 to 154.3 G (+28%), loop 2
          122.8 to 204.4 G (+66%), loop 3 154.0 to 170.7 G (+11%), so no loop is flat (h1's equal 154.5 and 154.4 G were
          main's loop 3 and the lag's loop 1). Loops 2 and 3 learn the same rules and do the same counted work in both
          arms (loop 2: `WORK` walk equal, match and op within 0.07%), so their rise is proving, not learning
          differently. Screening lagged pairs in scoring as unlagged ones are screened
          (h2; `docs/runs/2026-11-25/patches/h2-pair-screen.patch`: `machine_fallback` reads the pair with
          `Pair::parse`, so a lagged pair is decided by `differs_in` instead of an encoding search; landed as i1,
          `machine/lag.rs#counting_screens_a_lagged_pair_without_an_encoding_search`) changes nothing
          counted: run `2026-11-25-screen-ab` (`lag_ab.sh` with the lag exe as its first arm and the patch as its
          second) gives identical per-law lines on all 4 held-out bands, the same M (346) and held-out M (3486), and
          the same rules in 9 of 9 loops. It saves 3% of the lag's instructions (run `2026-11-25-screen-icount`,
          `docs/runs/2026-11-25/scripts/screen_icount.sh`: 630.5 G against 649.3 and 651.1 G), 15% of what the lag
          added; job CPU 496 against 492 s;
        - rules differ in 4 of 9 loops.

        The rest of the CPU rise beyond the work counts is the proofs of the newly accepted `shr1` rules (`tree_proof`,
        above), which no work-count site counts. Where those proofs go (j1, read from f2's lag profile by a survey and
        recounted by a skeptic): of `tree_proof`'s 34.2k samples (18.5% of the arm), the kernel's check of the case-tree
        lemmas (`Lemmas::ck`, mostly `def_eq_in` and `instantiate_n` reducing table bodies at every leaf) is 53.5%,
        building them (`StepProof::lemma`) 41% and the law's own per-position proof about 1%. Most of the build is the
        leaves: each of a lemma's 2^(inputs + carries) leaves builds the step, `phi` and `g` as expressions (about 12.1k),
        and `table_app` rebuilds every row of the same table at each call (7.4k); copying each proof out of its region
        for `discharge`, which only tests call, was 1.2k (dropped in l2 and restored in n1, since it bought nothing measurable: counted A B A B in run `2026-11-25-l2-l4-icount`, its workers retire 503.5 and 504.5 G
        before and 503.8 and 500.2 G after, no change beyond the runs' spread against the 0.6% the share predicts). A lag adds a carry per latch and delay, so a
        lagged lemma has 2^(added carries) times the leaves of its unlagged form. Proofs are not wasted (only the rules
        the miner chooses are proved, 55 with 0 failures in one task's log) and lemmas rarely repeat across candidates
        (93 hits in 2025 lookups). The candidates for a cheaper proof are in PARKED, "Cheaper case-tree lemmas for
        `tree_proof`". Landed from them (m1, 2fc61ca): `StepProof` builds each table's closed lambda once
        (`tables.rs#table_body`) where `table_app` rebuilt and hashed every row at each leaf. Counted A B A B (run
        `2026-11-25-m1-ab-icount`, `docs/runs/2026-11-25/scripts/m1_ab.sh`, salt 1, 2 lanes): 632.5 and 632.5 G before,
        520.0 and 519.1 G after (-17.9%; the workers 502.6 to 390.7 G, -22%), with the same rules, M and results in every
        loop and the same terms (`tree_proof_terms_are_pinned`). That is over three times the 5% the profile's share
        predicted, and the profile was not undercounting (p1: samply profiles of both arms, run `2026-11-25-m1-prof`,
        `docs/runs/2026-11-25/scripts/m1_prof.sh`, salt 1, the same rules; 99.6-99.8% of stacks rooted at the thread's
        start, none cut). Read within each arm (B's run was slower throughout, 4.27 against 2.53 G instructions per
        sample, so totals do not compare): the lemma build fell from 8.2% to 2.9% of the sweep, and every other share
        rose 1.05-1.07x, which is what a saving of about 5% of time looks like. The removed row loop retired about 20% of
        the instructions in about 8% of the time, so the count overstates the time win (an inference from the shares and a
        skeptic's recount; no timed A/B). What `tree_proof` costs on m1 (14.7% of the sweep): the kernel's check of the
        case-tree lemmas 10.8%, their build 2.9% (the step 2.0, `g` and `phi` 0.8), the rest 1.1%; the check runs
        under `tree_proof` alone. The lagged pairs own most of it (r2: run `2026-11-25-r2-ckprobe-2`,
        `docs/runs/2026-11-25/scripts/r2_ckprobe.sh` with `docs/runs/2026-11-25/patches/r2-ckprobe.patch` on cd9a9d8, one
        salt-1 sweep, kernel `work` and time per lemma built): 316 lagged lemmas of 1913 take 72% of the check's kernel
        work (37.8 M of 52.3 M) and 75% of its time (9.8 of 13.1 s), and 79% of the build's time (3.0 of 3.8 s).
        A guard on reachable carries passes its falsifier (s1: `docs/runs/2026-11-25/patches/l3-probe.patch` on ac607e9,
        one salt-1 sweep each). Run `2026-11-25-l3-count` (`docs/runs/2026-11-25/scripts/l3_count.sh`) counted the case
        trees: split carries first and close a carry prefix with no reachable completion in one node, and the 67 lagged
        lemma sets keep 0.438 of their nodes (the kill line was 0.7). The 445 unlagged sets keep 0.823, and 266 of them
        reach every carry vector. Run `2026-11-25-l3-measure` (`docs/runs/2026-11-25/scripts/l3_measure.sh`) then built
        and checked each arm in a fresh thread, so no arm reused another's caches, on every set with unreachable carries.
        All arms type-check. Lagged, the hypothesis form (`Id(I(c), true) -> Id(F_j, G_j)` plus the preservation lemma,
        dead prefixes closed by a shared `absurd` through `J`) takes 0.86 of the unguarded lemmas' check work but 0.48 of
        their build and check time (10.2 of 21.2 s). F_0 plus preservation takes 0.59 of two unguarded F_0 (the probe's
        pass line was 0.8). A mux form (`Id(mux(I, F, true), mux(I, G, true))`, dead prefixes `refl(true)`) checks too,
        but costs more: 0.995 of the work and 0.54 of the time. It is decided against. Unlagged sets break even (1.05 of
        the time). By pruned fraction, sets below 0.6 take 0.28-0.74 of the time, 0.6-0.8 about 0.97, and above 0.8
        1.18-1.38. A threshold at 0.6 would save 11.2 s of the 25.2 s, against 10.9 s for the uniform guard, so the
        uniform guard (t1) stands. The times are unpinned, from cold threads beside a sweep at 38% CPU, and they diverge
        from the work count as m1's did. Est. 3-5% of the sweep: the lagged lemmas' 10.4% at about 0.48, less the use
        sites' cost (the guard threaded through each position), which was not measured. An inference until the build's
        counted and timed A/B.
        Built (x1 and x2, branch l3; run `2026-11-25-l3-ab-icount`, `docs/runs/2026-11-25/scripts/l3_ab.sh`, one salt-1
        sweep at 2 lanes per run, A = d0dd636, B = 2d796b0 the guard, C = cb93428 with Moore classes over reachable
        carries only, which lowers m on the lagged laws where unreachable vectors had split a class; laws and `m.tsv` but
        its serve seconds identical in all six runs). Retired instructions, A B C A B C on CPU 4: A 520.5 and 519.6 G, B
        502.8 and 501.8, C 491.6 and 491.6 (A/A 0.17%). The guard takes 3.4% off the sweep (B/A, inside the 3-5%
        estimated) and reachable classes 2.1% more (C/B), 5.5% in all. Timed (run `2026-11-26-l3-ab-time12-4`, A C C A
        A C C A A C C A, total CPU 12%, CPUs 8 and 9 under 3%): every C run is faster than every A run, medians 24.3 s
        (23.7-24.6) against 27.9 s (25.3-29.2), best against best -6%. A's runs spread more than C's, so the median's
        -13% overstates it; read the win in time as 6-13% (an earlier A C A C, run `2026-11-26-l3-ab-time-9`, spread 31-37
        s within A and did not resolve the direction). Unlike m1, the time win is not smaller than the count's.
        Profiled on l3 (y2: run `2026-11-26-l3-prof`, `docs/runs/2026-11-26/scripts/l3_prof.sh`, one salt-1 sweep at
        default lanes as p1; 99.7% of stacks rooted at the thread's start): `tree_proof` is 9.2% of the sweep (14.7% on
        m1), the kernel's check of its lemmas 6.5% (10.8%), their build (`StepProof::lemma`) 1.9% (2.9%); shares within
        each profile, since the totals do not compare. `moore_encoding` is 3.0% (2.8%) with the reachable search added.
      - *The floor's share holds on the new base (v2, run `2026-11-24-v2-refloor2`, salts 1-3;
        `docs/runs/2026-11-24/scripts/refloor.sh`; `RF.exe`, the xgrid tree with t1's one spelling of not ported,
        `docs/runs/2026-11-24/patches/refloor-worktree.patch`, the check at r1's 20000 and the mines at 100).* R 4160,
        the 79200 arm 2510: 0.60 of R, against 0.61 before t1 at the same budgets (q2: 4568 and 2800) and 0.62 at the
        check's 1000 (6400 and 3965). t1 lowers them 9% and 10% (its mines relearn too), so it takes off part of what both share, not part of
        the extras' gain. Band 11's M per arm 44.2 and 28.9. The arm's job CPU is 7964 s against 449 (17.7x). The
        levelling fit was not rerun (two arms only).
      So of the owners named so far the check's join budget is a lever as large as the extras (R at 100000, with no
      extras, is at 4300, below every arm short of 39600 extras at the check's 1000), and the unprovable `shr1` laws
      are a part that levels like the rest. The floor stays
      about half of R under both. Whether the vocabulary owns it is still untested: the held-out laws have no `lt`.
  - *Landed: one spelling of not* (t1, `rewrite/rules.rs#build_fixed_rules`: the built-in `subnot`, `sub(-1, x) ->
    xor(x, -1)`, replaces `notsub` and `notsubl`; run `2026-11-24-t1-subnot-ab2`, gate salts 1-3, `a.exe` (115950a)
    against `b.exe` in `2026-11-24-t1-exes`, built by `docs/runs/2026-11-24/scripts/r1_build.sh`). The promoted rules
    with `sub(-1, ...)` sides are respelled, and the built-in `shrnot` with its own proof route is deleted: `subnot`
    then `shrdistxor` close its laws (`search.rs#shifts_of_a_not_distribute_without_a_machine_proof`). The mines relearn
    (rules differ in 9 of 9 loops); held-out M 3495 against 3780 (-7.5%, every salt lower), loop M 345 against 385
    (every salt lower), every band lower (band 11's M per arm 36.9 against 50.1); work counts 7-9% lower (walk, match,
    op), job CPU 559 s against 519 within its noise (an A/A of `b.exe`, run `2026-11-24-t1-subnot`: 540 and 559, M and
    work equal to a few ppm).
  - *Landed: serving and the held-out check join at 20000* (r1, `rewrite/join.rs#join_visit`; the mines keep 100,
    `driver.rs#mine_join_visit`; run `2026-11-24-r1-serving-20000b`, gate salts 1-3, `a.exe` (4c9895d) against `b.exe`
    in `2026-11-24-r1-exes`, `docs/runs/2026-11-24/scripts/r1_build.sh`). The mined rules are the same in 9 of 9
    loops; held-out M 3780 against 5166 (-26.8%, every salt 24-29%), loop M 385 against 447 (every salt lower), job CPU
    557 s against 553. The gate's peak commit rose to 14.8 GB (JOBS=3), past the wrapper's default cap of 12: the first
    run (`2026-11-24-r1-serving-20000`) died at it in both sides' arms (the launch cap now lives in `scripts/gate/gate.sh`).
  - *Landed: fresh slices of n = 319* (66a9810, `EXTRAS_N`; run `2026-10-28-land-n319`, gate salts 1-3, `R.exe` against
    `L319.exe` in `2026-10-28-land-exes`, JOBS=2, 39 min). The deep source and fresh slices of the grid's probe, with n
    set directly; shared slices, `STREAM_EXTRAS` and `GEN_F` are gone. Held-out M 5340 against 6400 (-16.6%), loop M
    440 against 477, job CPU 2921 s against 589 (5.0x), walk/match/op 7.12/28.21/6.35 G (walk 4.6x). Salts 1 and 3
    reproduce fresh 4950, f 0.08 exactly (n was 319 there; extras, rules and held-out M identical); salt 2 had n 317
    there and gives 1750 against 1701, inside the per-salt noise. Per 1000 laws, bands 11/13/15/17: 55.6/151.4/167.6/
    220.8 (base 53.1/177.1/208.6/274.8); free share .944/.849/.832/.779 (base .947/.823/.791/.725). The 4-growth
    sequence took 28.4 s on 4 threads per sweep process (salt 1), and peak process 5.1-6.2 GB.
  - *Cutting a mine short: the truncation ladder* (run `2026-10-28-ladder-f9900h2c`, 114 min beside the gates below;
    `docs/runs/2026-10-28/scripts/ladder.sh` under `R.exe`). Could a stop rule end a mine early for less held-out M
    than a smaller n costs? Offline: fresh 9900, f 0.08's 9 libraries (n 686-689 by salt), each cut without mining
    again, in choice order per mine, and each cut's held-out M from the gate's own check. A cut's cost is the mine
    seconds of the rounds that chose its kept rules (a lower bound: a stop rule still pays the sequence and serving).
    The last column takes a cut's share of mine seconds as its share of walk (no walk is counted per cut) and gives n
    at that walk on the fresh line (walk -4.28 + 0.0355 n G, 20.14 G at n 688) and the fit's held-out M there.

    | Cut | Rules | Mine seconds kept | Held-out M | Same walk on the n-curve |
    |---|---|---|---|---|
    | full (control) | 1332 | 100% | 4690 | n 688, 4737 |
    | drop0: rules fixing at least 1 straggler | 1057 | 84% | 4819 | n 600, 4842 |
    | m0: mine 0's rules only | 633 | 68% | 5482 | n 508, 4970 |
    | stop3: up to the third in a row fixing fewer than 2 | 357 | 45% | 5661 | n 377, 5200 |
    | drop1: rules fixing at least 2 | 328 | 43% | 5593 | n 365, 5223 |
    | stop1: up to the first fixing fewer than 2 | 265 | 37% | 6053 | n 329, 5305 |

    The control reproduces the arm's 4690. Every cut a mine could reach (m0, stop1, stop3) loses to a smaller n by
    460-750, past the arm noise of about 100: measured, fresh 4950, f 0.08 (n 317-319) got 5291 at 35% of this arm's
    job CPU and walk, where stop1 got 6053 at 37% of its mine seconds. drop0, a bound no stop rule reaches (a rule's
    fixes are known only once chosen), ties the curve. The gain is in the tail: dropping the 729 rules that fix
    exactly one straggler each (drop0 to drop1) costs 774, the 275 that fix none 129. A mine's late rules carry its
    held-out gain, so n is the lever and a stop rule is not. Not rerun on the n 319 libraries: the margins are 460-750
    against a noise of about 100, and the budget below is the cheaper lever.
  - *A join budget for the mines alone* (runs `2026-10-28-mjv-j500`, `-mjv-j250`, `-mjv-j100` and `-mjv-j250n688`,
    gate salts 1-3, `L319.exe` against one exe per arm in `2026-10-28-land-exes`: `mjv.patch` on 66a9810, where
    `MINE_JOIN_VISIT` sets `JOIN_VISIT` in each mine's env only, so the loops' serving and the held-out check keep
    1000; J100 and J250n688 are J250's bytes with their own `.exe.env`, the latter also `EXTRAS_N=688`; A arms reused
    from `-land-n319`; JOBS=2, 26, 21, 10 and 14 min, at 19-52% other load (the first two beside the ladder), so job
    CPU and work counts are the measures, not wall). Of a mine's search time 99% is failed joins, most at the budget
    (above). The n 688 arm's budget-1000 reference is fresh 9900, f 0.08 (run `2026-10-27-xgrid-f9900h2`, n
    687/686/689 by salt). Base without extras: held-out M 6400, loop M 477, job CPU 589 s, walk 1.53 G.

    | Mines' budget, n | Held-out M (salts 1/2/3) | Loop M | Rules | Job CPU | walk / match / op (G) |
    |---|---|---|---|---|---|
    | 1000, 319 (landed) | 5340 (1774/1750/1816) | 440 | 1037 | 2921 s | 7.12 / 28.21 / 6.35 |
    | 500, 319 | 5192 (1754/1691/1747) | 450 | 1088 | 1542 s | 3.16 / 13.21 / 3.33 |
    | 250, 319 | 5237 (1737/1690/1810) | 440 | 1152 | 974 s | 1.32 / 5.62 / 1.76 |
    | 100, 319 | 5166 (1730/1668/1768) | 447 | 1140 | 627 s | 0.36 / 2.01 / 0.83 |
    | 0, 319 (third round) | 5271 (1752/1761/1758) | 469 | 1134 | 534 s | 0.00 / 0.26 / 0.26 |
    | 1000, 688 (fresh 9900, f 0.08) | 4690 (1559/1516/1615) | 431 | 1332 | 8870 s | 20.10 / 87.25 / 17.53 |
    | 250, 688 | 4577 (1533/1492/1552) | 424 | 1389 | 1671 s | 2.98 / 14.15 / 3.94 |
    | 100, 688 (third round) | 4622 (1501/1495/1626) | 426 | 1475 | 1247 s | 0.80 / 4.78 / 1.79 |

    A lower budget in the mines costs no held-out M down to 100, and saves most of the mining. At n 319, 500, 250
    and 100 are lower than 1000 by 148, 103 and 174, against a noise of about 140 for a difference of two arms (1.4 x
    100), and lower in all nine salt pairs (three budgets by three salts); loop M is level (440-450). At 100 the job
    CPU is 21% and the walk 5% of the landed design's: held-out M -19.3% against the base at 1.06x its job CPU
    (landed: -16.6% at 5.0x), the walk 24% of the base's. At n 688, 250 against 1000 is -113 (lower on all three salts), loop M 424 against
    431, at 19% of the job CPU and 15% of the walk; against the base -28.5% at 2.84x its job CPU, and against the
    landed design -14.3% at 57% of its job CPU. Along n at 250 held-out M falls 5237 to 4577 for n 319 to 688, about
    860 per e-fold (769 at 1000): the budget lowers the n-curve's cost without flattening its gain. The mines choose
    5%, 11% and 10% more rules at 500, 250 and 100 (n 319), and 4% more at 250 than 1000 at n 688. A guess, not
    tested: a pair the join no longer meets within the budget stays a straggler, so a rule that shortcuts it now
    scores, and serving at 1000 keeps the shortcut ("Derivability prune": a derivable rule is a shortcut, not
    redundant). Per 1000 laws, bands 11/13/15/17, and free share: at 500 49.8/149.1/163.9/216.0, .950/.851/.836/.784;
    at 250 52.7/152.5/162.8/215.9, .947/.848/.837/.784; at 100 57.1/150.2/160.4/208.2, .943/.850/.840/.792; at 250,
    n 688 51.1/129.9/141.9/187.3, .949/.870/.858/.813 (budget 1000 at n 688: 46.6/129.8/148.3/198.2, .953/.870/.852/
    .802). Band 11 is the one band that gets worse, at 100 (55.6 to 57.1) and at n 688 (46.6 to 51.1); band 13 at n
    688 is level (129.8 to 129.9); every other band improves. With the mining this cheap, building the 4-growth
    sequence is a third of the job: 34.0% of a sweep's busy samples at 100 (salt 1, run `2026-10-28-mjv-prof`,
    samply on a debug-info build of the J exes' code, taken beside the next round's gate, so shares only; it repeats
    that arm's rules), and the loops' 2-growth build another 12.4%. The two builds run one after the other, 4 threads
    each, before any loop starts: 31 of the sweep's 56 s. Inside the 4-growth build, grouping (`pool_conjectures`)
    is 52%: its exhaustive width-4 value vectors 31 points, reallocating each term's group key 9.4 (the 4096-byte
    vector is copied, then one byte pushed), the rest in the frame and its inlined hashing of those keys. The
    open-law filter is 33% (`Classes::normalize` 27), and growth and sorting the rest. Frames in
    `docs/runs/2026-10-28/rows/2026-10-28-mjv-prof.txt`; what it means for a lazy build is in `PARKED.md`, "Build the
    stream sequence lazily". At 250 the build's share is lower, at most 23% by 4 threads times that arm's logged
    build walls (55.7 s over the salts; the walls vary 13.7-28.4 s with load).

    **Landed 2026-10-30** (the mines' `JOIN_VISIT` defaults to 100, `MINE_JOIN_VISIT` overrides; serving and the held-out check keep 1000). Gate on current `main`, salts 1-3, A = the same exe with `MINE_JOIN_VISIT=1000`, B = the default (run `2026-10-30-land-mine100`, untimed, JOBS=2, other load 94%, so counts only): held-out M A 5340 (1774/1750/1816), B 5166 (1730/1668/1768), the 2026-10-28 numbers to the unit; loop M 440 against 447 (145/150/145 against 145/153/149); job CPU 3561 s against 788 s (22%, against 21% then); op count 6.3 G against 0.82 G. Rules differ in all 9 loops (the budget changes what the mines find). Frontier per band (free share, loops' rules; A then B): 11 .944 / .943, 13 .849 / .850, 15 .832 / .840, 17 .779 / .792, table alone .762 / .693 / .635 / .602.

    A third round (runs `2026-10-28-mjv-j0` and `-mjv-j100n688`, set up as above: J0 and J100n688 are J250's bytes
    with `MINE_JOIN_VISIT=0`, and 100 with `EXTRAS_N=688`) tried budget 0, a mine with no join at all, and 100 at n
    688. Both lost salt 3 to a hang (below; fixed, and salt 3 rerun, which gives the table above its "third round"
    rows), so every arm is recounted here on salts 1-2 from its gate's per-salt lines (base: the A arm of
    `2026-10-27-xgrid-f9900h2`; bands per 1000 laws from the arms' `held_bands.txt`, the table-only lines left out;
    the script, `docs/runs/2026-10-28/scripts/salts.sh`, prints salts 1-2 then salts 1-3):

    | Mines' budget, n | Held-out M (salts 1/2) | Loop M | Rules | Job CPU | walk / match / op (G) | Bands 11/13/15/17 |
    |---|---|---|---|---|---|---|
    | base, no extras | 4170 (2037/2133) | 323 | 416 | 433 s | 1.06 / 3.34 / 0.75 | 50.7/174.3/204.4/267.9 |
    | 1000, 319 (landed) | 3524 (1774/1750) | 295 | 693 | 1980 s | 4.58 / 18.06 / 4.17 | 53.5/148.6/165.0/222.2 |
    | 500, 319 | 3445 (1754/1691) | 302 | 720 | 962 s | 1.97 / 8.40 / 2.14 | 51.2/148.3/161.0/215.6 |
    | 250, 319 | 3427 (1737/1690) | 296 | 748 | 603 s | 0.83 / 3.57 / 1.12 | 49.7/148.6/160.5/214.3 |
    | 100, 319 | 3398 (1730/1668) | 298 | 739 | 389 s | 0.23 / 1.28 / 0.54 | 54.8/148.0/157.6/207.7 |
    | 0, 319 | 3513 (1752/1761) | 319 | 734 | 320 s | 0.00 / 0.15 / 0.17 | 66.3/152.3/162.2/206.6 |
    | 1000, 688 (fresh 9900, f 0.08) | 3075 (1559/1516) | 294 | 878 | 5752 s | 12.92 / 56.93 / 11.31 | 45.0/127.0/145.8/196.5 |
    | 250, 688 | 3025 (1533/1492) | 285 | 899 | 1122 s | 1.90 / 9.05 / 2.55 | 50.8/128.5/138.6/188.0 |
    | 100, 688 | 2996 (1501/1495) | 287 | 968 | 626 s | 0.51 / 3.06 / 1.15 | 47.5/127.3/143.6/182.6 |

    Budget 0 is no better than 100, and probably worse. Its held-out M is level with the landed design's (3513
    against 3524) and above 100's by 115, on both salts but by 22 and 93, which is at the noise (about 115 for a
    two-salt difference: the 140 above scaled by the root of 2/3). The clearer signs are loop M, the highest at n 319
    (319 against 295-302, higher on both salts), and band 11: 66.3 against 49.7-54.8 at every budget from 100 to 1000
    (band 13 152.3 against 148.0-148.6), while band 17 is level with 100's (206.6 to 207.7). Dropping the join
    entirely (the walk falls below 0.001 G) saves only 18% of 100's job CPU (320 s against 389 s), since what is left
    is the sequence builds, serving, and the mines' own rewriting and scoring (the held-out check runs outside job
    CPU). So 100 stays the lowest budget measured to cost nothing, and "mines don't join" is not shown to be as good.
    Why the easy band would lose first is not measured. Nor does budget 0 extend the rise in rules chosen (734
    against 739 and 748 at 100 and 250, 693 at 1000), which the straggler guess above would predict; that guess
    stays untested.

    At n 688, 100 holds: held-out M 2996 against 3025 at 250 (salt 1 lower by 32, salt 2 higher by 3) and 3075 at
    1000, loop M 287 against 285 and 294, at 56% of 250's job CPU and 11% of 1000's. Against the base it is -28.2% at
    1.45x its job CPU on these salts (100 at n 319: -18.5% at 0.90x; 250 at n 688: -27.5% at 2.59x; landed: -15.5% at
    4.57x), and against 100 at n 319 it is -402 at 1.61x. Along n, 319 to 688 lowers held-out M by 402 at both 100
    and 250 (449 at 1000): the budget keeps the n-curve's gain. The mines choose 8% more rules at 100 than at 250 at
    n 688, where at n 319 the two are level (739 and 748). Band 17 is the lowest of any arm (182.6); band 11 is 47.5
    against 45.0 at 1000.

    The hang. On salt 3 one mine of each arm went silent, its thread busy, until stopped by hand 1 h 53 min (budget
    0) and 1 h 28 min (100 at n 688) after its log's last line, and the arm failed. Rerun alone on a debug-info build of the same code (runs
    `2026-10-28-hang-j0` and `-hang-j100n688`, `docs/runs/2026-10-28/scripts/hang_probe.sh`), each hung again: a
    mine thread passed 120 s of CPU within 4 minutes of the start, where a whole salt takes 46-62 s of wall. 40 stack samples of the spinning thread
    (`stack_sample.ps1`, no debugger) put all 40 inside `embeds`' code (38 named `embeds`, 2 its inlined `Term::node`)
    and all 40 under `rewrite` called from a mine's
    `Scorer::score_laws` (frames in `docs/runs/2026-10-28/rows/2026-10-28-hang-j0.txt` and `-hang-j100n688.txt`).
    `embeds` (`crates/church-bv/src/rewrite/rewriter.rs`) is the cycle cut's homeomorphic-embedding test, run by `cut_at` against
    the terms on the rewrite path (before the fix only those no larger than the term at hand), innermost first, both
    for the cut itself and for the memo's check of a cached result. It recursed
    both on "match at this node" and "skip a node of t", with no memo and no size check inside the recursion, so one
    pair of subterms could be reached along exponentially many paths. The terms compared are deep: the last sample of
    each rerun holds up to 138 (budget 0) and 496 (100 at n 688) nested `embeds` frames, each one node further down
    `t` (stale stack words count too, but the per-sample counts are steady), so these configurations, on salt 3,
    reach a rewrite over a hundred nodes deep where the recursion blew up. No sweep at the landed configuration had
    hung (the landing gate's three salts and the other 12 salt runs of the first two rounds, `-mjv-j500` and
    `-mjv-j250` then `-mjv-j100` and `-mjv-j250n688`, passed), but the code was on main.

    The fix (a5cb874, 9c09edf). `embeds` decides each pair of subterms once, in a map per top-level call, and settles
    a pair by size: no term embeds in a smaller one, and between terms of equal size embedding is equality (pointer
    equality, since terms are hash-consed). A call now takes at most |subterms of `s`| x |subterms of `t`| steps.
    Most calls are settled by size before any map is made, which keeps the memo's cost down: with a map for every
    call `embeds` was 1.64% inclusive of a sweep's busy samples, with the size test first 0.51%, against 1.76%
    before the fix (100 at n 319, salt 1, runs `2026-10-28-embeds-prof`, `-embeds-prof2` and `-mjv-prof`; shares
    only, all taken under load; frames in `docs/runs/2026-10-28/rows/`). Answers are unchanged: a unit test compares
    it with the old recursion on all 5.9 M pairs of terms over ADD and AND up to sizes 5 and 7
    (`embedding_matches_the_plain_recursion`), another needs an answer within 10 s on a pair of chains of one
    operator that the old code did not give (`embedding_long_chains_finishes`), and each loop chooses the same rules
    as the old code's run of the same arm and salt (salt 1 at 100, n 319 and n 688). Salt 3 of both arms then ran
    through (runs `2026-10-28-mjv-j0f` and `-mjv-j100n688f`, the A arm reused): 132 s and 218 s of wall where the
    hangs had run 1.5-2 h. A profile of salt 3 at 100, n 688 (run `2026-10-28-embeds-prof-n688s3`, beside salt 1's
    `-embeds-prof-n688s1`) has 8% more busy samples than salt 1, `embeds` at 1.01% against 1.00% and `rewrite` at
    25.1% against 25.5%: no costly region is left.

    On salts 1-3 (the "third round" rows above) the round's findings hold. Budget 0 is above 100 by 105 (5271 against
    5166; by salt +22, +93 and -10), within the noise of about 140, with loop M still the highest at n 319 (469
    against 440-450) and band 11 still the worst (65.4 per 1000 laws against 49.8-57.1, free share .935 against
    .943-.950); it is -17.6% against the base at 0.91x its job CPU (0.74x on salts 1-2; its salt 3 ran at 87% other
    load). At n 688, 100 is above 250 by 45 (4622 against
    4577; by salt -32, +3 and +74), also within the noise, and below 1000 by 68, with loop M 426 against 424 and 431,
    and the mines choose 6% more rules than at 250. Against the base it is -27.8% (250: -28.5%) at 2.12x the base's
    job CPU, but salt 3's job CPU is inflated by load: it ran at 80% other load and took 621 s, against 299 and 327 s
    for salts 1-2 (250 at n 688: 549, 573 and 549 s; budget 0's salt 3 took 214 s at 87%, against 156 and 163 s). The
    work counts don't depend on load: at n 688, 100's op count is 45-46% of 250's and its walk 26-28% on each of the
    three salts, so salt 3 costs no more at 100, against 250, than salts 1-2 do, and the salts 1-2 job CPU ratio (56%
    of 250's) stands. Not measured: the budget without extras.

