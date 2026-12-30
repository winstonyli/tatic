## The rewriter and the mined rules

### Derivability prune (negative, 2026-10-10)
Prototype (reverted): drop each rule that the built-in rules plus the earlier kept rules prove machine-free (`rewrite_law`, width 4),
in mining order as Enumo's `minimize`. It dropped 1 of 8 (add3), 0 of 8 (sbo3, cmp3d), 2 of 25 (u3, salt 1) and 3 of 28 (u3, salt 2)
rules. M on 300 held-out shuffled laws (salt 1, skip 1000; CHECK_FAST) rose with the pruned library: u3 salt 1 sbo3 30 -> 49,
cmp3d 9 -> 15; u3 salt 2 sbo3 49 -> 51, cmp3d 13 -> 14; add3 0 -> 0. A derivable rule is not redundant for a directed, budgeted
rewriter: it is a shortcut (Enumo's fast-forwarding makes the same point). The libraries are already almost irredundant, so the
25-rule plateau is not redundancy. Any prune must be judged by M, not derivability.

### A rewrite cycle behind cmp3d's leftover laws (2026-10-10)
Of the 31 cmp3d laws that need a machine proof under the own library, 20 used up the whole rule budget (200 steps; no law does
without a library; sbo3: 2 of 17). The cause is a cycle between a mined rule and the built-in ones:
`lt(x, sub(y, z)) -> lt(x, add(sub(x, y), z))` (mined) undoes `lt(x, add(x, y)) -> lt(x, sub(0, y))` and `sub(x, 0) -> x`
(built in), so `lt(y, add(y, z))` loops until the budget runs out. The budget is shared by both sides of a law, so the other side
is left half-normalised, and the pair needs a machine proof that is larger than the one without the library (more carries, for
example 6/4 instead of 4/4; `normal_forms` now prints them). 9 of the 31 laws need no machine proof at all without the library.
On the same 31 laws the kernel visits are 11.6M without the library and 48.1M with it.

The mined rule grows in the rule order (`x` occurs twice on the right), so the order check would reject it; it got in as a
*cross-side* rule (three or more variables, abstracted from the two sides of a law), which the miner admits without an order
check, leaving the budget as the only guard against cycles (`search.rs`, `ok_order`). Its reverse direction goes down in the order.
**Ordering cross-side rules makes M worse (negative, reverted).** Orienting each cross-side candidate by the rule order (reversed
when only the reverse goes down, dropped when neither does), re-mining the salt-1 libraries and re-running the loops (count-only)
raised total M everywhere: cold 542 to 624 (cmp3d, add3, sbo3), seeded cmp3d 109 to 153, add3 62 to 124, sbo3 41 to 122; the
libraries' own mining streams went from 45 to 80 (cmp3d). The growing cross-side rules do useful work in every family, not only the
one that cycles. Some ordered runs still used up the budget (sbo3 seeded: up to 6 laws in a batch), so the order alone does not
stop it either.

Kept: a tripwire. `rule_set_kernel_check` counts the laws that used up the rule budget (`CHECKED ..., N used up the rule budget`),
and the loop driver (`driver::loop_stream`; it replaced `scripts/loop_stream.sh` (deleted in 5d92f8d), 5d92f8d) writes it as the sixth column of `m.tsv` and as `exhausted=` in its last line. cmp3d's own library: 23
of 300 laws; no library: 0.

### Per-side rule budget; rejecting cycling candidates is a negative result (2026-10-11)
**Each side of a law now gets the whole budget** (`rewrite_law`). Afterwards the budget is what the hungrier side left, so the
tripwire still counts a law whose either side used it up. With libraries re-mined under it (salt 1; sbo3's library is unchanged,
add3's and cmp3d's differ by one rule each), total M against `loop_dd1` (shared budget):

| | cmp3d | add3 | sbo3 |
|---|---|---|---|
| cold | 231 to 224 | 183 to 183 | 128 to 121 |
| seeded (own library) | 109 to 74 | 62 to 67 | 41 to 40 |

On cmp3d's 300-law timing batch, the old library cut M from 31 to 24. Wall time pinned to two cores on a quiet machine
(load 9-14%, RTP off; best of two runs, alternating):

| exe | no library | own library |
|---|---|---|
| shared budget | 47.7 s | 46.1 s |
| per-side budget | 47.3 s | 34.6 s |

So the own library now saves 1.37× instead of 1.03×. sbo3's batch is unchanged at 5.8 s. The cycles themselves remain: 28-32
seeded cmp3d laws per stream still use up the budget, now on one side only.

**Rejecting a candidate that makes a mining-batch law use up the budget makes M worse (negative, reverted).** The miner scores at
40 steps (`RULEMINER_STEPS`). With the old libraries, 197 of sbo3's 200 mining-window laws normalize in at most 40 steps and 3
cycle, so a 40-step budget does detect the cycles. But rejecting every candidate that makes even one law cycle throws out the
best rules. sbo3 lost `add(sub(x, y), z) -> add(sub(z, y), x)` (+18 fixed). The libraries' own windows went from 12 to 24
(sbo3), 20 to 35 (add3) and 45 to 51 (cmp3d), and mining took about twice as long. Loops (with per-side budget too) gave seeded
cmp3d 103, add3 91, sbo3 56 against 74 / 67 / 40 without the rejection, and cold 222 / 195 / 144. No law used up the budget in
any of those runs. A cycle on a few laws costs time; a rejected rule costs M on many.

**Why ordered sbo3 still cycled** (the oriented runs above). It is a true cycle, not 200 steps being too few. On
`sub(sub(z, x), sub(y, z))` five steps repeat until the budget runs out:
`sub(sub(x, y), z) -> sub(x, add(y, z))`, `add(x, sub(y, z)) -> sub(x, sub(z, y))`, and three uses of the permutative
`sub(x, sub(y, z)) -> sub(z, sub(y, x))`. By default, a rule is checked once against the rule order, or for a tie against a rule-level
tie-break (`rule_order_or_tie`), and then fires on every instance unchecked. Only permutative rules are checked per instance, and
then by `show()` order. Those are different orders, so steps that mix them need not terminate. `PERM_ORDER=lpo` checks every tied instance against
one path order. On those three batches it removes all 7 exhausted laws, but M rises from 8 to 18, with libraries mined under the
default order.

Diagnostics then kept: `rule_set_kernel_check` (since ce3b4beb the `church-bv rule-set-kernel-check` subcommand) prints `EXHAUSTED <law>` per law; `normal_forms` (deleted in 5ff5a03e) gave each side its own budget and
prints `steps a/b`.

### Cycle cut; lpo and a cycling penalty are negative results (2026-10-11)
Three ways to stop the rewrite cycles, each with libraries re-mined under it (salt 1, per-side budget), total M (cmp3d / add3 / sbo3):

| | cold | own library | laws using up the budget, own |
|---|---|---|---|
| per-side budget (baseline) | 224 / 183 / 121 | 74 / 67 / 40 | 91 / 60 / 11 |
| `PERM_ORDER=lpo`, mined and served | 262 / 223 / 189 | 170 / 154 / 156 | 128 / 0 / 0 |
| miner penalty (`RULEMINER_CYCLE=1`) | 228 / 195 / 135 | 74 / 61 / 40 | 92 / 16 / 11 |
| **cycle cut** | **214 / 183 / 123** | **68 / 61 / 35** | **0 / 0 / 0** |

- **lpo (negative, deleted).** Checking every tied instance against one path order costs too much coverage: the libraries mined
  under it are worse everywhere, and cmp3d's unordered cross-side rules still cycle. `PERM_ORDER` is gone, with the older `tie`
  mode (section 87, never the default and not rerun), since the cut covers the cycles both modes targeted.
- **Penalty (negative, deleted).** A newly cycling law costs the candidate what a lost fix would. It helps own add3 (61 vs 67)
  and loses on every cold stream (+47 in all).
- **Cycle cut (kept, default).** Rewriting is deterministic apart from the step budget, so `rewrite(t)` called while `t` is
  already being rewritten further out can only repeat that work. `rewrite` keeps the path of terms in progress and returns `t`
  unchanged (proof `refl`) on a repeat, so the chain ends after one lap instead of at the budget. The rewrite memo does not cache a
  result that a cut shaped, and replays an entry only where the path in force cuts none of the terms it took up (law 168 under
  Open). Tests: `rewrite_cycles_are_cut` (sbo3's five-step cycle; fails with the cut disabled), `memo_hits_match_fresh_rewrites_under_cycling_rules`.

Serving time with the cut, on the 300-law calibration batches (pinned to two cores, quiet machine at 5-15% load, RTP off; best of two
alternating runs):

| batch | no cut, per-side libraries | cut, same libraries | cut, libraries mined under it |
|---|---|---|---|
| cmp3d | 34.3 s (M 24, 23 exhausted) | 26.2 s (M 21, 0 exhausted) | 26.0 s (M 21) |
| sbo3 | 5.7 s (2 exhausted) | 5.2 s | 5.0 s |

So the cut alone makes cmp3d serving 1.31× faster. Against no library (47.3 s, measured earlier without the cut), cmp3d's own library now saves about 1.8×,
up from 1.37× (per-side budget) and 1.03× (shared budget).

Cross-family transfer was rerun under the per-side budget (`docs/loop-result.md`, findings 3-4; that file was deleted with
the families' results on 2026-10-26: `git show 00a21d9:docs/loop-result.md`).

### Why add3 did better with sbo3's library; scoring every orientation is a mixed result (2026-10-11)
The miner keeps one candidate per left side before scoring: the smallest right side, ties broken by `show()`. For add3's
`sub(sub(x, y), z)` that kept `sub(sub(x, z), y)` (permutative) and dropped `sub(x, add(y, z))`, which sbo3's library has. So add3's
library oriented its `sub` chains the other way. Serving add3 batch 0 (salt 1, phases 1-3) with its own library, sbo3's, and its own
with the two chain rules swapped for `sub(sub(x, y), z) -> sub(x, add(y, z))` gives M 46, 36 and 27.

Scoring every right side per left side (re-mined at salt 1, total M):

| | add3 | sbo3 | mix3 | cmp3d |
|---|---|---|---|---|
| mine, one per left side / every | 18 / 10 | 12 / 12 | 14 / 9 | 30 / 31 (96 s / 427 s) |
| own loop | 61 / 40 | 35 / 41 | | 68 / 91 |
| cold loop | 183 / 173 | 123 / 124 | | 184 / 214 |

It fixes add3 and mix3 but makes sbo3's and cmp3d's own loops worse and cmp3d's mine 4.5x slower (each left side's rivals are scored
separately). Kept one per left side.

Rescoring only the winner's rivals (a rival replaces the winner on a strictly higher gain, proved lazily) costs little. On add3's
mine it took `sub(sub(x, y), z) -> sub(x, add(y, z))`, the rule sbo3 has. Still mixed (salt 1, total M, committed miner / rivals):

| | add3 | sbo3 | mix3 | cmp3d |
|---|---|---|---|---|
| mine | 18 / 5 | 12 / 12 | 14 / 9 | 30 / 43 (96 s / 163 s) |
| own loop | 61 / 28 | 35 / 35 | | 68 / 83 |
| cold loop | 183 / 179 | 123 / 130 | | 184 / 211 |

cmp3d's loss comes from greedy myopia, not from the rival. Its round 3 took the rival `add(sub(x, y), z) -> sub(add(x, z), y)`.
Round 5 then took the inverse `sub(add(x, y), z) -> add(sub(x, z), y)` at -1 fixed laws for a 7697 size cut, and the pair cycles
(cut after one lap). Reverted; the patch is not kept.

Refusing such winners does not rescue it (salt 1, total M; a refused candidate scores gain 0):

| variant | own add3 / sbo3 / cmp3d | cold add3 / sbo3 / cmp3d |
|---|---|---|
| committed miner | 61 / 35 / 68 | 183 / 123 / 184 |
| refuse a winner that uncovers any covered law | 115 / 86 / 82 | 188 / 155 / 203 |
| rivals + that refusal | 89 / 79 / 71 | 173 / 154 / 219 |
| rivals + refuse a net loss in covered laws | 28 / 35 / 94 | 179 / 130 / 211 |

- **The per-law refusal is far worse everywhere.** Good rules that fix many laws often uncover one, and its mines fall behind too
  (ref M: sbo3 12 to 20, add3 18 to 38).
- **The net refusal does block cmp3d's inverse rule.** Its cold loops are identical to rivals alone, but cmp3d still loses (ref
  mine M 46, own loop 94 with 4 laws using up the budget). The rival itself is the problem there. `add(sub(x, y), z) ->
  sub(add(x, z), y)` scores +43 fixed under the miner's 40-step budget, yet serving the same laws under the 200-step budget leaves
  more machine proofs. Mining and serving disagree on it.

All variants reverted. A rival orientation is worth revisiting only once the miner scores rules the way serving uses them (the
same budget), or the gap between the two is understood.

### cmp3d's library lost its general rules to the round cap (2026-10-11)
After the growth cut, cmp3d's ref mine (salt 1, 400 laws, 8 rounds) no longer picks `sub(sub(x, y), z) -> sub(x, add(y, z))` or
`add(sub(x, y), z) -> add(sub(z, y), x)`. Both are still candidates. After the four big rules (+32, +41, +34, +20 fixed) they are
worth little on cmp3d's own laws, and the 8-round cap ends the mine first: rounds 5-8 fix +6, +3, +3, +1. With 16 rounds they
come back in rounds 10 (+1) and 12 (+3). Rounds 13-16 fix nothing and only shrink terms. Seeding loops with that 16-rule library
(salt 1, total M; `driver::loop_stream` with `LOOP_MODE=ref ROUNDS=16`, then `driver::sweep` stages `cross:add3,sbo3 own:cmp3d`):

| seeded loop | 8-round cmp3d library | 16-round |
|---|---|---|
| add3 | 147 | 57 |
| sbo3 | 95 | 59 |
| cmp3d (own) | 68 | 60 |

The loops seeded from add3's and sbo3's libraries reproduced exactly (48, 46). A rule worth +1 on its own family can be worth
dozens of laws on another, so a family's mine can't judge transfer, and a round cap set for one family's laws trims general rules.
`driver::sweep` now runs every ref mine with 16 rounds (loops still mine 8 per batch). Rerun at salt 1 (stages `mines own cross
pooled:mix3`; cold loops don't use a library): add3's and mix3's mines stop by themselves at 8 and 2 rules (libraries unchanged),
sbo3's at 10 (two `or` rules added; own loop 35 to 31), and cmp3d's reaches the cap (mine 83 to 109 s). Every seeded total is
equal or lower; the changed ones are those above and sbo3's own.

**No cap (kept).** Uncapped, cmp3d's ref mine stops by itself at the same 16 rules (it stops once no candidate fixes a law or
shrinks the terms), so every library is identical. The cap still cut 8 of the loops' per-batch mines at 8 rules. Removing it
everywhere (`RULEMINER_ROUNDS` and the driver's `ROUNDS` now default to no cap) left every seeded total equal or lower (sbo3 from
add3's and cmp3d's libraries 48 to 47 and 59 to 58) and cut cmp3d's cold loops from 180 to 167. A stop rule such as "two rounds
without a fixed law" was not needed. The full sweep (`mines own cold cross cold:mix3 pooled:mix3`) took 638 s.

**Scoring on other families' laws (mixed result).** The direct way to score a candidate on laws outside its family is to mine on
their union: `mines:u3` (stride 11, B=100, K=4, uncapped) stopped by itself at 17 rules (70 s), then stage `mixed` seeds the
loops with it. Salt 1, total M, cold / own / pooled / u3: cmp3d 167 / 60 / 60 / 42, add3 183 / 60 / 42 / 57, sbo3 123 / 31 / 32 /
41, mix3 (held out) 60 / - / 10 / 17. The u3 library is the best one for cmp3d but worse than the pooled one elsewhere, mix3
included. It takes add3's `sub` chain orientation (`sub(x, add(y, z)) -> sub(sub(x, y), z)`, `sub(sub(x, y), z) -> sub(sub(x, z),
y)`), the one that conflicts with sbo3's and that the pooled library drops (see "Why add3 did better"). Scoring on more laws does
not fix an orientation choice, so the union mine does not replace pooling. Salt 2 agrees (u3 best only for cmp3d: README table).

**Down-weighted foreign stragglers (negative, reverted).** A prototype `RULEMINER_FOREIGN=<family>:<stride>:<laws>,..` also scored
the stragglers among the other families' phase-0 laws (each ref mine's window; disjoint from the loops' phases 1-3), each fix
worth 250 against 1000 for an own law, with candidates still drawn from the family's own stragglers only. The general `sub` rules
then win the first rounds (on sbo3, +25 to +52 foreign fixes each). But the uncapped miner already picks them, so the libraries
barely change: sbo3's only reorders, add3's adds one rule, cmp3d's mostly reorders (one comparison rule swapped for two others).
Salt 1, total M, baseline / foreign: own add3 60 / 57, cmp3d 60 / 58, sbo3 31 / 31; add3 from cmp3d's library 57 / 64; pooled
add3 42 / 47, sbo3 32 / 37, cmp3d 60 / 58, mix3 10 / 10; other cross cells within 1. Ref mines took 1.6-2x longer (cmp3d 118 to
187 s). Mixed at best and costlier, so reverted. The pooled cells moving with a reorder alone (sbo3's library holds the same
rules) means rule order affects serving, which no experiment here controls.

### Rule order (2026-10-11)
`rule_step` applies the first rule whose left side matches, so overlapping rules give different normal forms in different list
orders. Serving the salt-1 pooled library (no mining, phases 1-3, total M) in its mined order and five shuffles: add3 53 and 47-62,
sbo3 43 and 38-52, cmp3d 63 and 63-70. A spread of up to 15 laws from order alone is as large as many differences in the tables
above (and explains the pooled cells that moved with a reordered library in the foreign-straggler test).

**Fix (kept):** `Rules::new(...).mined()` installs the run-time rules most specific first (larger left side first, ties by text), and the
job's rules are replaced only through `Job::with_rules` (14efd91; this paragraph's older names, `set_extra_rules` and `RULE_TABLE`, are gone), so any order of the same rules serves identically (test `rule_order_does_not_change_rewriting`,
which fails without the sort). Ordering by text alone gave the same totals on this library; specificity was kept because a
specific rule is usually an exception to a general one. Served in all six orders: cmp3d 63, add3 47, sbo3 45 every time. The miner
scores candidates in the same order, so mining and serving still agree, and its memo argument holds (a rule that matches no traced
term changes nothing wherever it sits).

Re-baselined with the full sweep (`mines mines:u3 own cold cross pooled mixed cold:mix3 pooled:mix3 mixed:mix3`, salts 1 and 2;
README table). Ref mines reach far lower M with more rules (salt 1: sbo3 1 with 18 rules, was 10 with 10; add3 8 with 16, was 18
with 8; cmp3d 13 with 31, was 24 with 16; u3 5 with 35, was 16 with 17), and the loops seeded with a family's own or the pooled
library roughly halve (salt 1 / 2: add3 own 30 / 33, was 60 / 46; cmp3d own 33 / 40, was 60 / 61; sbo3 own 27 / 40, was 31 / 48;
pooled add3 27 / 33, sbo3 24 / 38, cmp3d 36 / 43, mix3 7 / 17). One regression: cmp3d's 31-rule library seeds other families
much worse (add3 108 / 100, was 57 / 87; sbo3 91 / 105, was 58 / 82), though still far below cold. cmp3d's ref mine takes 206 s
(was 118 s).

**The regression is one lost general rule.** cmp3d's new library gained 22 specific `lt` rules and lost 7, among them `add(sub(x, y),
z) -> add(sub(z, y), x)`. Appending that one rule (salt 1 loops) takes add3 from 108 to 65 and sbo3 from 91 to 58, leaves cmp3d's
own loop at 33, and leaves the control cells (add3 from sbo3's library 38, sbo3 from add3's 51) unchanged. As with the round cap,
a rule worth little on its own family (here the specific `lt` rules already cover those laws) is dropped, though it is what
transfers. The pooled library carries add3's and sbo3's general rules, so it is unaffected.

**Specific first is not an arbitrary choice.** Serving the salt-1 pooled library (no mining, phases 1-3) under three orders, total
M cmp3d / add3 / sbo3: specific first 43 / 34 / 29 (sum 106), general first (smallest left side first) 68 / 53 / 48 (169), mined
list order 68 / 50 / 45 (163). That library was mined under specific-first, which favors it, but the older pooled library mined in
list order also served better under it (155 vs 159). Order matters this much, so options for later (parked): learn a priority
per rule in the miner (fits the order to the batch, and pooling reopens it), learn which rule wins at each overlapping pair
(needs a critical-pair finder), or complete overlapping pairs Knuth-Bendix style so the order stops mattering (most work; the
step budget and cycle cuts would bound it).

**How many pairs overlap.** `rewrite::rule_overlaps` (syntactic unification, variables renamed apart) lists every pair whose
left sides unify, the second at a non-variable position of the first; `OVERLAP_RULES=<file>` with the ignored test
`rule_overlap_report` (deleted in 5ff5a03e) printed them. In the salt-1 pooled library (56 rules) all 56 rules overlap something: 1035 ordered pairs,
of which 817 are below the root (the inner rule rewrites a subterm the outer one would match; rule order does not decide these,
the traversal does), 100 are at the root with one left side an instance of the other (specific first settles these), and 118 at
the root otherwise (59 unordered pairs; there specific first is only a size-then-text tie-break). Most of the 118 are comparison
rules (`lt(x, sub(y, z))` against a dozen `lt(.., sub(y, add(..)))` rules); the rest are the `sub`/`add` chain orientations, e.g.
`sub(x, sub(y, z)) -> add(sub(x, y), z)` against `sub(sub(x, y), z) -> sub(x, add(y, z))`. So learning a winner per overlapping
pair means about 60 decisions at the root, and completion would face about 1000 critical pairs: per-pair learning is a modest job,
completion a large one.

**Keeping general rules by a tie-break: no-op.** The miner's candidates are already sorted by left side size (one per left side,
`search.rs`), and a round's winner breaks gain ties toward the earlier candidate, so ties already go to the smaller left side.
The lost cmp3d rule was not tied: under specific first, the specific `lt` rules already cover its laws, so it gains nothing on
cmp3d. Keeping it needs a gain from laws outside the family (the union mine and foreign scoring above), or a library made by
pooling.

**Children first is right (outermost is a negative result).** `rewrite` normalizes a node's children before trying rules at the
node, so an inner overlap goes to the inner rule. A switch that tried the library rules on a node before its children (removed)
served the salt-1 pooled library at cmp3d / add3 / sbo3 205 / 71 / 34, against 43 / 34 / 29.

**Conflicts that happen.** `RULE_CONFLICTS=1` makes serving (`search::rule_set_kernel_check`) count, per term rewritten, each later
rule that would also have rewritten it, and print `CONFLICT <terms> <winner>  OVER  <loser>` (`WITH` since preferences
went, 2026-10-23). Serving the salt-1 pooled library
hits 63 distinct pairs on phase 0 and 62 on phases 1-3, some with built-in and promoted rules (the static count covers only the
library's own rules).
The most frequent (252 terms on phases 1-3) is between two pooled rules with the same left side, `sub(x, sub(y, z))` rewritten to
`add(sub(x, y), z)` or to `add(sub(z, y), x)`: pooling concatenates libraries, so it can keep two orientations of one left side,
and then only the text tie-break picks. The switch was removed with nothing setting it (cleanup CU4e, 2026-10-27); read it with
`git show b984ec2:tests/church_bv/rewrite.rs` (`print_rule_conflicts`, `rule_step`).

**Learned preferences** (since deleted with the preference phase and the pooled libraries, b63d5ed; `RULE_PREFER` and `scripts/prefer_flips.sh` are gone). Lines `winner  OVER  loser` in a library (`rules.txt`; first a `RULE_PREFER=<file>` switch): where both
rules would rewrite a term, the winner does, whatever the order. `scripts/prefer_flips.sh` learns them for a library: it collects the
conflicts on phase 0, serves each flipped pair alone on phases 0-3, and keeps the flips that lower phase 0's M (about 20 min with 3
workers). Total M over cmp3d, add3 and sbo3, train (phase 0) and test (phases 1-3):

| pooled library | conflicts | kept | train | test |
|---|---|---|---|---|
| salt 1 | 63 | 4 | 26 to 20 | 106 to 89 (cmp3d 43 to 40, add3 34 to 26, sbo3 29 to 23) |
| salt 2 | 42 | 3 | 28 to 27 | 142 to 137 |

Phase 0 predicts the rest: at salt 1, every flip that lowered phase 0 lowered phases 1-3, and the worst flips on phase 0 were the
worst on phases 1-3. The salt-1 winners let a `sub(x, sub(y, z))` rule beat `sub(sub(x, y), z) -> sub(x, add(y, z))` (-13 test
alone): the specific-first order is wrong there. Preferences are per library: the salt-1 file on the salt-2 library gives 142 to
136. At salt 2, three flips each give -4 train and -11 or -8 test alone, but kept together only -1 and -5: two of them demote the same
rule in favor of different winners. Keeping flips one at a time and rescoring the rest after each (greedy, like the miner's rounds)
should recover that. The serving runs use no mining (`LOOP_MODE=none`), so these are serving gains on a fixed library. Learning them
inside the miner is measured below: a family's own mine hardly ever has conflicts to learn from.

### Ablating the fixed rewriter and prover parts (2026-10-11)
`ABLATE=<names>` switches off one hand-written part. Serving only (`LOOP_MODE=none`, `CHECK_FAST=1`) on phases 1-3, salt 1, total
M over cmp3d, add3 and sbo3, with the salt-1 pooled library and with no library:

| ablated | pooled library | no library |
|---|---|---|
| nothing | 106 | 828 |
| `zero`, `not`, `chain`, `fold`; in `prove_eq`: `eq_pos`, `eq_cong`, `eq_bitcong`, `shrmask`, `generalize` | 106 | 828 |
| `eq_truth` (truth table over atoms) | 110 | 832 |
| `collapse` | 185 | |
| `promoted` (the 35 promoted rules) | 234 | |
| the 21 built-in `rules()` | 257 | |
| `tree` | 318 | |
| `assoc` | 373 | |
| `comm` | 880 | |

Nine parts never decide a law on these streams, with or without mined rules; all names are wired (`eq_truth` and the others move
M). With no library they also change nothing on mix3, cmp3, u3 and u3w (111, 5, 299, 327). But the unit tests need two of them for
`shr1` laws, which these streams never send through them: without `eq_pos` the shift-of-a-not laws need a machine
proof (`shifts_of_a_not_distribute_without_a_machine_proof`; measured with the built-in `shrnot`, deleted in t1, 2026-11-24), and without `shrmask` that test and
`shr_mask_proves_root_shift_laws_over_arithmetic_and_rejects_false_ones` fail. The other seven (`zero`, `not`, `chain`, `fold`,
`eq_cong`, `eq_bitcong`, `generalize`) can each be off with every unit test passing. The two-variable families (shl, shr, lt,
mul) were not served.

**Deleted (2026-10-11): six of them.** Switching all seven off at once raised M (pooled 106 to 123, no library 828 to 870):
`zero` (`x + 0`) and `chain` (sums a constant carry reduces, `x + 0` among them) cover each other, so each alone looked
redundant. With either one back, all seven families and both libraries give the numbers above exactly. `chain` stayed, as the
general case; `zero`, `not`, `fold`, both congruences and `generalize` (with `shared_subterm` and `GENERALIZE_ABOVE`) are
gone. The tests of folding and of large shared sums still pass, now by the remaining steps. One-at-a-time ablation misses
parts that back each other up; check a deletion set together before deleting. `comm` (sorting operands) matters most: the mined rules are learned on top of a canonical operand order. The library was mined
with every part present, so a large rise means the library relies on that part, not that it could not be learned.

### Preferences and rival orientations in the miner (2026-10-11)
Two greedy extensions of the miner, A/B'd with `driver::sweep` (`mines own cold pooled`) at salts 1 and 2:
- **Preferences** (`RULEMINER_PREFS=1`; on during the A/B, then off by default and used only on pooled libraries, below; since deleted with the preference phase, b63d5ed, 093ffc1): after
  the rounds, collect the conflicts on the scored laws and flip the pair with the largest gain, rescoring after each flip, until
  no flip gains; the flips are written into `rules.txt` as `winner  OVER  loser` lines, which serving and later mines read.
- **Rivals** (a switch during the A/B, now always on): after a round's winner is chosen, score the other right sides of its left
  side on the same laws; one with a larger gain replaces it, if proved.

Total M (own, cold and pooled loops on phases 1-3; mines is the four ref mines on phase 0):

| | mines s1 | own s1 | cold s1 | pooled s1 | mines s2 | own s2 | cold s2 | pooled s2 |
|---|---|---|---|---|---|---|---|---|
| baseline | 29 | 90 | 447 | 87 | 24 | 113 | 451 | 114 |
| preferences | 29 | 88 | 446 | 87 | 23 | 112 | 450 | 112 |
| rivals | 23 | 74 | 472 | 75 | 21 | 104 | 450 | 158 |
| both | 23 | 72 | 472 | 75 | 21 | 103 | 452 | 151 |

Preferences barely help. The ref mines learned one preference in all, since a family's own rules are chosen one at a time on
top of each other and rarely conflict. The loops' mines learned 13, 8 of them in pooled loops, where conflicts come from
pooling, but the pooled loops' M hardly moved: a batch's mine already adds rules for the laws a conflict breaks, while
`prefer_flips.sh` measured serving a fixed library (106 to 89). The phase also roughly doubled mine times (wall times are rough:
an orphaned sweep shared the machine for the first ~20 min).
Rivals replace 3-4 winners per add3 mine and one per sbo3 mine, all `sub`/`add` chain orientations: add3's own loops drop from
30 to 14 (salt 1) and 33 to 22 (salt 2), and salt 1's pooled loops from 87 to 75. But salt 2's pooled add3 rises from 33 to 71,
and salt 1's cold cmp3d from 163 to 181. Pooling drops two hand-picked add3 orientations that conflict with sbo3's
(`driver::sweep`); the rivals change add3's orientations, so the drop list no longer matches them.

**Preferences learned on the pooled library (kept; since deleted with the pooled libraries and the preference phase, b63d5ed, 093ffc1).** The pooled stage now keeps every library's rules (no hand-picked drop
list) and has each family learn preferences on it: a mine on the family's phase-0 stream (its ref mine's settings) with no rule
rounds, only the preference phase, on the pooled library; that family's pooled loops start from the result
(`pooled_<family>/rules.txt`). It takes 12-68 s per family and learns 0-5 preferences. Pooled loops, total M on phases 1-3,
from the libraries mined with rivals:

| pooled library | salt 1 | salt 2 |
|---|---|---|
| baseline (no rivals, drop list) | 87 | 114 (add3 33) |
| rivals, drop list | 75 | 158 (add3 71) |
| rivals, everything pooled | 67 | 165 (add3 79) |
| rivals, everything pooled, learned preferences | **60** | 129 (add3 43) |

The learned preferences win back most of salt 2's loss, but salt 2's add3 stays 10 above the baseline. The top preference at
salt 2 (+7000 on add3's phase 0) lets add3's own `sub(xor(x, -1), y) -> sub(-1, add(x, y))` beat `sub(x, sub(y, z)) ->
add(sub(x, y), z)` (in all three libraries) on terms both match, against the specific-first order.
Over own, cold and pooled loops and both salts, the kept setup (rivals; preferences only on pooled libraries, since deleted, b63d5ed; rivals remain) totals 1289 against
the baseline's 1302: own and pooled gain, and salt 1's cold loops lose 25 (447 to 472).

**The cold loss is a greedy path loss, not the orientation.** Most of it is cmp3d phase 3 (56 to 69), whose second batch goes
from 6 to 20 after the first batch's mine; every new straggler is an `lt` law. Serving that batch under the first mine's rules:
the base set gives 6, and with only the rival orientation swapped in still 6; the rivals run's set gives 20, and with its winner
swapped back 22. What differs is the rest of the set. The base mine chose the general `lt(x, sub(y, z)) -> lt(x, add(sub(x, y),
z))` (+11 in-sample; without it the base set gives 24). In the rivals run the rival's larger round gain (+14 against +10) won
round 2, the general rule never led a later round, and specific `lt` rules took the rest. Adding the general
rule to the rivals set gives 17, not 6, since the specific rules fire first. The rivals set is worse on the mined batch too, not
only on the next one: its mine covers 38 of the 43 stragglers against the base mine's 42, and serving the mined batch gives M 5
against 1 (14 with the general rule added). So the larger one-round gain led to a worse finished set: greedy myopia, not
overfitting. Salt 2's cold loops do not lose (451 to 450). Lookahead (below) fixes it.

*Held-out scoring (negative, reverted).* Rank each round's candidates by the smaller of their gains on the even- and odd-indexed
stragglers (guard laws in both), then by the full gain. On this loop it changes nothing (69 both ways): most gains are +1, so the
smaller half is 0 for nearly every candidate and the ranking falls back to the full gain; it only swapped the order of the first
two `sub` rules. It targets overfitting, which this loss is not.

**Lookahead on rival swaps (kept; removed 2026-10-26 with the three-variable pool, "Kept: the pool over three variables").** When a rival would replace a round's winner, the mine finishes the rest of its rounds both
ways (greedily, rivals taken, no further lookahead) and keeps the choice whose finished set has the larger value (the gain's
measure as a total; ties to the rival). On the loop above it keeps the winner and reproduces the base run (56; 42 of 43 covered).
Sweeps (`mines own cold pooled`), total M:

| | mines s1 | own s1 | cold s1 | pooled s1 | mines s2 | own s2 | cold s2 | pooled s2 |
|---|---|---|---|---|---|---|---|---|
| rivals | 23 | 74 | 472 | 60 | 21 | 102 | 450 | 129 |
| rivals + lookahead | 23 | 74 | **451** | 60 | 21 | 102 | 450 | 129 |

It overrode 6 of 33 swaps, all in cold loops' mines (cmp3d, add3, sbo3); the ref mines' swaps all held, so own and pooled are
unchanged. All loops now total 1266, against 1302 without rivals. Cost: ref mines 1.8-3.5x slower where swaps occur (add3 42 to
102 s and 49 to 173 s), sweeps 27-29% longer (883 to 1120 s, 988 to 1272 s; two sweeps at a time).

*Lookahead over runners-up too (negative, removed).* Each round's alternatives also took the next best proved candidate (k = 2:
winner's rival, winner, runner-up), each finished greedily. On the cmp3d loop above it changed nothing (56); the sweeps lost
everywhere but salt 2's cold loops: own 74 to 84 and 102 to 117, cold 451 to 467 and 450 to 450, pooled 60 to 65 and 129 to 165
(all loops 1266 to 1348); the ref mines' own M 23 to 21 and 21 to 23, 2-3x slower. A guess, untested: at a rival swap both
sides are the same left side, scored on the same laws, while a runner-up is a different rule, and picking among different rules by
their finished in-sample value fits the mined batch more closely than the greedy choice does.

*Runners-up chosen held out (negative, reverted, 2026-10-12).* A test of that guess: the same three alternatives (rival,
winner, runner-up), each finished greedily on the even-indexed stragglers and valued on the odd-indexed ones, and the other way
round, summed (2-fold; guard laws in both folds; the rounds still choose on every straggler; ties to the earlier alternative).
Sweeps against HEAD (with the rival-scoring fix, same rows):

| | mines | own | cold | pooled | loops |
|---|---|---|---|---|---|
| HEAD | 23 / 21 | 74 / 102 | 451 / 450 | 58 / 99 | 583 / 651 |
| held-out runners-up | 21 / 20 | 85 / 103 | 435 / 454 | 66 / 91 | 586 / 648 |

All loops 1234 both ways: the in-sample version's loss is gone (so the guess holds in part, the in-sample choice overfit), but
nothing is gained. It moves M between families rather than lowering it: cmp3d own 33 to 46 and pooled 31 to 41 on salt 1;
add3 cold 166 to 150 (salt 1), sbo3 pooled 40 to 32 (salt 2). cmp3d's ref mines were 3.5-4.5x slower (266 to 923 s, 170 to
763 s) and the sweeps about 2.3x longer (shared machine). Patch kept out of the repo; the greedy choice stays.

*Lookahead cache (kept, exact; removed with the lookahead 2026-10-26).* A round depends only on the set of rules chosen so far (`set_extra_rules` sorts them), and the
alternatives' greedy paths often reach the same set in another order, so the miner keeps each set's pick and finished value; the
kept alternative's path is also the next rounds' own. Same choices on the cmp3d loop; picks 47 to 36, and 467 to 180 with three
alternatives a round (316 to 137 s). Full sweeps reproduce every own, cold and pooled
row; sweeps 1120 to 747 s and 1272 to 732 s (two at a time), ref mines 472 to 293 s and 435 to 233 s, so the rival lookahead now
costs less than it added.

*Rule-set evaluations reuse the last one's memo (kept, exact).* Each evaluation of a chosen set (`state`) is seeded with the
previous evaluation's rewrite memo, minus the entries whose trace has a term matched by a rule added or removed since
(`RewriteMemo::filtered`). On the cmp3d cold loop, same choices and M 56; time in these evaluations 9.4 to 2.1 s and 1.1 to 0.3 s
per mine, loop wall time best 46 to 38 s (two runs each, alternated, the machine at ~50% load from other work). Full sweeps
reproduce every own, cold and pooled row at both salts (times not comparable: CPU at start 27% against 14%). Keeping the
candidate scorers' memos across picks too would need worker threads that live for the whole mine (the memos hold thread-interned
expressions); not done, since scoring already reuses 87% of law evaluations across rounds (89868 of 103100 on cmp3d).
Not exact for joins until 2026-10-22: a kept failed join stayed failed after the join store gained a path for its pair,
which made a mine loop forever (60d8116; "Hidden twins beyond two-leaf nodes", "A miner hang").

### Operand order: `show()` wins, also with the promoted rules re-learned under each order; comm is not mined back (2026-10-12)
Learning operand order (learned-vs-fixed.md, candidate 1) is only worth it if the order matters and the current one is not
already good. A temporary switch put one term order behind the three places that use it (the bitwise operand sort with constants
last, `add` comm and left-comm, and the instance check of permutative rules) and ran full sweeps (mines, own, cold, pooled) with
the `show()` order, its reverse, and size first (then `show()`), plus `ABLATE=comm` under the `show()` order. A default-order run
reproduced salt 1's HEAD rows exactly. Total M (salt 1 / salt 2):

| | mines | own | cold | pooled |
|---|---|---|---|---|
| `show()` (current) | 23 / 21 | 74 / 102 | 451 / 450 | 58 / 99 |
| reversed | 29 / 29 | 132 / 147 | 500 / 486 | 106 / 89 |
| size first | 20 / 17 | 98 / 117 | 478 / 457 | 76 / 117 |
| `ABLATE=comm` | 86 / 79 | 177 / 222 | 799 / 798 | 161 / 248 |

The order matters (own loops up to 1.8x), and the current one wins 13 of the 16 pairwise comparisons (each stage and salt against each other order); the exceptions are size first's mines and
reversed salt 2 pooled. Per family the picture is a little more mixed (size first: salt 1 pooled sbo3 11 against 14, salt 2 own
sbo3 39 against 40), but no other order wins a family on both salts. Without the built-in comm the miner does not mine it back
usefully (cold loops 451 to 799, 450 to 798), though each library holds one or more `add` swap rules. The 35 promoted rules were
mined under the `show()` order, which biases the test toward it. Without them (`ABLATE=promoted`, same three orders, the probe's
build), the ranking turns over:

| `ABLATE=promoted` | mines | own | cold | pooled |
|---|---|---|---|---|
| `show()` | 33 / 29 | 139 / 164 | 542 / 497 | 125 / 160 |
| reversed | 31 / 34 | 160 / 142 | 524 / 515 | 143 / 124 |
| size first | **19 / 19** | **120 / 118** | **498** / 510 | **88 / 101** |

Size first wins 7 of 8 cells (all but salt 2's cold loops), and `show()` is last or second in every other. Per family the best
order varies: own loops, add3 26 / 28 best under `show()` / reversed (salt 1 / 2), sbo3 31 / 34 under size first, cmp3d 43 /
46 under `show()` / reversed. This suggested the earlier verdict came from the promoted rules, which are worth far more than the order (the
`show()` order with them, own 74 / 102, beats every order without them).

The fair comparison re-promotes under each order by one procedure (below) and sweeps with that set in place of PROMOTED:

| re-promoted under its own order | mines | own | cold | pooled |
|---|---|---|---|---|
| `show()` | 23 / 21 | 74 / 102 | 451 / 450 | 58 / 99 |
| size first | 30 / **15** | 106 / 129 | 475 / 454 | 79 / 124 |

`show()` reproduces HEAD's rows exactly, though its set differs from PROMOTED in 4 rules (below). Size first wins 1 of 8 cells
(salt 2's mines). By family the loss is cmp3d (own 33 / 40 under `show()`, 55 / 68 under size first) and add3 (14 / 22 against 22
/ 36); sbo3 does better under size first on salt 2 (own 40 to 25, pooled 40 to 24) and salt 1's pooled loops (14 to 10). So the
`ABLATE=promoted` reversal came from the missing rules, not from the order: with the promoted rules re-learned under each order,
`show()` wins. Learning one global order is parked (no better order found); the only remaining signal is per family (sbo3 under
size first), which would need the order learned per family together with that family's promoted rules. The switch is removed.

Where PROMOTED came from (design spec part 2, section 60): `rule_miner` on the older mul, shl, lt and shr families (none a sweep
family), on 2026-10-02's miner (before rivals, lookahead, preferences and the growth cut); 20 rules of the first round, then 15
of shr's second-round 17 ("useful", a filter not written down). Their left sides are literal patterns over normal forms in the
`show()` order, so under another order many cannot match. The fair test above re-promotes under each order by one procedure,
with no promoted rules in force: round 1 mines mul (`MULMINER_MAX=5`), shl (300 laws) and lt (150 laws); round 2 mines those and
shr (`RULEMINER_DEEP=1 MINER_SUB=1 RULEMINER_STRIDE=3`, 900 laws) with round 1's rules in force; every chosen rule is promoted.
Each order gives 35 distinct rules. Under `show()` the set is PROMOTED but for 4 rules: it lacks `xor(shl1(-1, 0),
shl1(shl1(-1, 0), 0)) -> shl1(sub(0, -1), 0)` and `sub(-1, sub(x, -1)) -> sub(shl1(-1, 0), x)`, adds `sub(x, xor(x, -1)) ->
sub(shl1(x, 0), -1)` and `shr1(sub(0, -1), 0) -> shr1(0, 0)`, and orients `sub(x, add(y, x))` to `add(0, sub(0, y))`; so the
undocumented "useful" filter changed about two rules. Under size first the set is the same but for 3 rules mirrored in operand
order. Each mine takes 20-100 s.

### Drops of the mine's own rules (negative, removed, 2026-10-12)
Learned-vs-fixed candidate 2 (the miner's greedy search): a chosen rule that later rules make redundant, or that shadows a later
rule, stays, since the preference phase drops only a pooled base's units. A temporary switch made each rule the mine chose a drop
unit of its own (same move, same 2000 floor) and logged every candidate's gain; full sweeps with preferences on in every mine,
with and without it. The two are identical on every stage (salt 1: mines 23, own 72, cold 450, pooled 56; salt 2: 21, 102, 452,
98). Of 642 own-rule drop candidates over both salts, none gains: 6 are 0 and 636 lose. So greedy mines leave no rule whose
removal helps in-sample, even below the floor, and backward elimination has nothing to work on; the greedy loss documented
above ("The cold loss is a greedy path loss") is a path the greedy never took, not a rule it should not have kept. Preferences in
every mine against HEAD: own 74 to 72 (salt 1), cold 451/450 to 450/452, pooled 58/99 to 56/98; mine times not comparable (the
runs shared the machine with other sweeps).

### Rivals scored by counting only (fix, 2026-10-12)
With the promoted rules out (`ABLATE=promoted`), `rule_miner` on shl panicked ("rule mined is not provable") on the rival
`sub(x, shl1(x, 0)) -> sub(shr1(0, 0), x)`: rivals are scored before they are proved, and scoring built each firing rule's proof,
which `add_tree_law` cannot do with `shr1`. Rivals are now scored with `SCORE_ONLY` (counting only; the rewritten terms do not
depend on the proofs), and `score_laws` keeps a caller's `SCORE_ONLY` instead of resetting it. Full sweeps reproduce HEAD's mines,
own, cold and pooled rows on both salts (23/74/451/58, 21/102/450/99).

### Promotion as an iterated sweep: one iteration pays a little, the second does not (2026-10-12)
Aim: move the promoted rules from "learned once" to "learned in the run" (learned-vs-fixed.md). Three framings:
- *Re-run the section-60 procedure inside the sweep* (rejected as a first step): bookkeeping only. Under `show()` it reproduces
  HEAD's rows exactly ("Operand order"), so it moves no number; worth doing only once the iteration below pays.
- *Promote from the sweep families' union* (rejected): already measured as the union mine (`mines:u3`) and as down-weighted
  foreign stragglers, both mixed, with pooling better ("Scoring on other families' laws", "Down-weighted foreign stragglers").
- *Iterate the sweep* (run): a sweep's output is the next sweep's starting base, the cycle's "proved laws compiled into rules
  that make later work cheaper". Today every ref mine starts from the built-in and promoted rules alone. In iteration k+1 the ref
  mine of family F starts from iteration k's pooled library for F (`pooled_<F>/rules.txt`: the three libraries with F's learned
  preferences and drops) and mines its phase-0 stream on top of it.

**Mechanism (kept; since removed with the families, 093ffc1: `MINES_WARM` and the stage names `mines own`, `pooled`, `pooled:mix3` are gone, and the warm seed is now `WARM_RULES=<file>`):** `MINES_WARM=<sweep dir>` seeds each ref mine with `<dir>/pooled_<fam>/rules.txt` through `LoopCfg.warm`,
as the pooled loops are seeded; a family with no pooled library (mix3) mines cold. Iteration 0 is a HEAD sweep (`mines pooled`);
iteration k+1 runs `mines own` with `MINES_WARM` on iteration k, then the existing pooled stage on its libraries. Iteration 1's own
loops against iteration 0's pooled loops isolate what the ref mine adds on phase 0: both serve phases 1-3 from F's pooled base and
mine each batch on top. No leakage: every base is mined on phase 0, the loops serve phases 1-3. Total M (salt 1 / salt 2):

| | ref mines | own | pooled | pooled text lines (with repeats) |
|---|---|---|---|---|
| iteration 0 (= HEAD) | 23 / 21 | 74 / 102 | 58 / 99 | 60 / 47 |
| iteration 1 | 16 / 15 | **55** / 90 | 57 / **85** | 176 / 105 |
| iteration 2 | 14 / 15 | 58 / 85 | 65 / 85 | 529 / 267 |

(Ref mines' M is in-sample, on the phase 0 the base was fitted to.) The falsifier passes: iteration 1's own loops are lower on
both salts (58 to 55, 99 to 90). Best loops: 157 (iteration 0 pooled) to 142 (iteration 1 pooled; 145 own). By family, salt 1
own: cmp3d 31 to 24, add3 13 to 10, sbo3 14 to 21; salt 2 every family at or below. Iteration 2 adds nothing: own 58 / 85, and
its pooled loops lose on salt 1 (65; add3 10 to 16) while the libraries keep growing (salt 1 cmp3d 31, 48, 61 rules). The pooled
text repeats each base once per library (60 to 529 lines), the duplication the per-family pooled text was meant to remove; it
starts to cost at iteration 2 (pooled 65 against own 58, pooled stage 284 to 922 s), but since own loops also stop improving
there, removing it would at best reach iteration 1's rows, so it was not built. The pooled preference mines' phase-0 M (cmp3d
13 / 11 at iteration 0, 7 / 9 after) shows where the room was: cmp3d. Cost of an iteration: about 220-240 s of ref mines and own
loops, plus 260-280 s of pooled stage, two sweeps at a time.

**From `ABLATE=promoted`: the iterations do not recover PROMOTED (negative, 2026-10-12).** The same procedure (`mines own
pooled` per iteration, `MINES_WARM` on the previous one) with the promoted rules out, iterations 0-3, both salts in parallel
(`docs/runs/2026-10-12/scripts/iterate_np.sh`, rows `npit<k>_<salt>`). Total M (salt 1 / salt 2):

| | ref mines | own | pooled | pooled cmp3d text lines | sweep s |
|---|---|---|---|---|---|
| iteration 0 (no promoted) | 33 / 29 | 139 / 164 | 125 / 160 | 60 / 48 | 640 / 916 |
| iteration 1 | 24 / 18 | 115 / 144 | 120 / 140 | 181 / 138 | 389 / 466 |
| iteration 2 | 24 / 18 | 119 / 140 | 108 / 140 | 495 / 387 | 850 / 923 |
| iteration 3 | 23 / 18 | 107 / 140 | 107 / 140 | 1393 / 1102 | 5040 / 2808 |
| HEAD (promoted, iteration 0) | 23 / 21 | 74 / 102 | 58 / 99 | 60 / 47 | |

Salt 2 stops at 140 from iteration 2; salt 1 creeps down (125 to 107) while the sweep slows 8x, the text roughly tripling each
iteration (each warm base is repeated in every library the next pooling concatenates). By family, iteration 3's pooled loops
against HEAD's: salt 1 sbo3 58 against 14, cmp3d 37 against 31, add3 12 against 13; salt 2 add3 47 against 22, cmp3d 54 against
37, sbo3 39 against 40. So PROMOTED stays "learned once": it was mined on the older mul, shl, lt and shr families (above, "Where
PROMOTED came from"), whose patterns these sweep families' phase-0 streams do not supply, and the iterated sweep (which helps on
top of PROMOTED, 157 to 142) is not a substitute for it.

Not run: pooled loops on the held-out mix3 across iterations (`pooled:mix3`). Not tested by any of this: the promoted rules' precedence (they are tried before
the run-time rules, which a warm base is).


### `lt` as a word pays on its own laws, counted only (the lt-word spike, 2026-11-20)

The question under goal 2 (`ROADMAP.md`, "Goals"): does one extension of the vocabulary, added by hand, pay on the laws
that need it? The extension is `lt` below a root, as a word (a 0/1 value zero-extended to n bits), so a comparison can
sit under `and`/`or`/`xor`. Design and the pre-registered rule: `docs/superpowers/specs/2026-11-19-lt-word-spike-design.md`
(with the r1/s1 decisions). The kernel half is on main
(`docs/superpowers/plans/2026-11-21-lt-word-kernel-port.md`, 2026-11-22). On main's arms it moved no result: rules
same in 9 of 9 loops, equal M, held-out M per band and `walk` per salt, and every mining log line the same as a set (run
`2026-11-21-ltk-gate-ab2`). Only the miner's speculative `match` and `op` counts moved, by at most 14 and 6 ppm per
task, against an A/A of the base exe at 16 and 1.4 ppm (run `2026-11-22-ltk-gate-aa`): `match` sits inside that noise,
`op` above it at first sight (985 against 447 summed over the 18 mining tasks). A second A/A and a B/B (runs
`2026-11-22-ltk-gate-aa3`, `2026-11-22-ltk-gate-bb`) put the same-exe spread at 615 and 651 summed, 2.3 and 4.6 ppm at
most per task. Over all eight arms, pooled mining `op` was 699893086-699893409 for A's five and 699893347-699893561 for
B's three: B's mean about 0.3 ppm higher, the ranges overlapping, and A alone moving 0.5 ppm between runs. `match`
shows no shift either. So no work change is separable from the miner's speculative noise, and both stay under the
gate's 1% floor for mining counts. The miner half stays on branch `lt-word` (`PARKED.md`, "`lt` as a word in the miner").
One same-run gate of main against the miner half's gate exe (`b.exe`, built at `fecbb0e`), salts 1-6, put its control
held-out M at 10533 against main's 10240 (+2.9%), higher on 5 of 6 salts (salt 5 lower by 32), with training M 1055
against 890, the mining walk 1.40x and job CPU +33% (run `2026-11-22-ltf-gate`; main's arm repeated its salts 1-3
held-out M exactly).

- **The laws.** Seven streams over the pairs `{LT, op}` grow laws with `lt` under other operators. A class test keeps
  the ones that need a fact about `lt` below a root, and the band is the first 1000 kept laws of size 11
  (`held_lt.txt` on the branch). At root-only `lt` (arm A) the rules free 22 of the 1000 in every loop: held-out M 978
  a loop, 2934 a salt (run `2026-11-20-ltw-arm-a`).
- **The A/B.** B is `lt` as a word: every term has the one sort `bv n`, the machine's root-`lt` proofs are lifted to n
  bits, and the miner's pool builds terms over `LT` (46,105 terms in 4,757 classes, against a planned 16-17k, because
  `lt` joins the operator loop at every size; it costs about 0.08 s of candidate generation per mine (5.4 s against A's
  4.0 s over 18 mines) and 192 MB of commit, one 4096-byte value vector a term, beside about 4.8 GB of peak commit per
  gate job, so it needs no cap: runs
  `2026-11-21-ltw-y2-pool` and `2026-11-21-ltw-y2-empty`). P is B's executable on A's rules, so B against P is the effect of mining
  under B. Salts 1-3, 3 loops each, every cell count-only (`CHECK_FAST=1`). Runs `2026-11-20-ltw-gate-ab` (A, B) and
  `2026-11-20-ltw-cell-p` (P); A reran and reproduced its stage-0 rules byte for byte, and P equals A on every count.

| salt | `held_lt` M, P | `held_lt` M, B | cut | control held-out M, P | control held-out M, B | control cut |
|---|---|---|---|---|---|---|
| 1 | 2934 | 2369 | 19.3% | 1849 | 1855 | -0.3% |
| 2 | 2934 | 2123 | 27.6% | 1721 | 1709 | +0.7% |
| 3 | 2934 | 1948 | 33.6% | 1706 | 1818 | -6.6% |
| all | 8802 | 6440 | 26.8% | 5276 | 5382 | -2.0% |

- **Verdict: yes, by the pre-registered rule.** The cut is positive in each salt, larger than the control cut over the
  9 loops, and at least 8%. The three signs are three rule-set draws on one fixed law set, a noise read, not evidence of
  generality over laws. The control moved the other way: B's rules hold back more lt-free laws, most in salt 3, likely because of
  the larger pool under the same budget (an inference: nothing here separates the two).
- **What the rules are.** B chose 166 distinct rules with an `lt` below a root, for example
  `and(lt(x, y), lt(y, x)) -> 0`. The branch's final review checked each by evaluating every input (width 4, and width 5
  for rules of three variables or fewer), and all hold. Each B loop read 44-53 distinct straggler pairs with an `lt`
  below a root (A's: 50-59), above the 20 that would have made a no unanswered.
- **Limits.** The cells count, using the counting screen, which is weak on 0/1-valued pairs (`PARKED.md`, "The counting
  screen is weak on 0/1-valued pairs"), and a built proof through an `lt` below a root needed `witnessed`'s `lt` arm
  (the `good_lt_word` witness), which item 5 added on the branch.
- **Item 5: the counted laws build (2026-11-21).** Per salt, the sample walked the 1000 held `lt` laws at stride 7 and
  checked each in its own process, under B's loop-3 rules and then P's, until it had 10 that B frees and P does not.
  Each of those 30 was then fully checked under B, with proofs built and kernel-checked, and all 30 passed (pass rule:
  at least 30 found and 90% built). Salts 1, 2 and 3 visited 84, 77 and 60 laws, and 2 laws per salt were freed by P
  too. B freed 12 of 84, 12 of 77 and 12 of 60 visited laws (14%, 16%, 20%), against 176, 237 and 216 of 1000 in the
  gate's batch check: 16% against 21% pooled. That gap is which laws the walk visited, not how they were checked: the
  221 visited laws freed 36 one law a process and 36 in one process, under B's gate exe and `b5.exe` alike, and
  `b5.exe` freed the gate's 176, 237 and 216 of 1000 exactly (run `2026-11-21-ltw-followup`). The salts share one
  walk, so their samples overlap: the 30 found are 18 distinct laws, five of them found in all three salts. So the
  count verdict's yes now has proofs behind a sample of it: run `2026-11-21-ltw-item5-sample`, exe `b5.exe` built at
  `f7a4d64` on branch `lt-word`, script `scripts/study/ltw_sample.sh` (deleted in 50f210e7, as are the three below). The builds rest on `witnessed`'s `lt` arm: B's
  gate exe, built before it, builds 4 of the 30 (1, 2 and 1 a salt); each of the other 26 fails the kernel's type
  check on its witness and panics (same run, `scripts/study/ltw_followup.sh`, deleted). This yes does not
  count toward the defined-operator table (`PARKED.md`, "Defined operators inside `Term`, and normal forms that fold
  them"): it measured a base operator added by hand.

The verdict reader was `scripts/study/ltw_verdict.sh` (deleted; its check, `scripts/study/ltw_verdict_check.sh`,
had 16 fixture cases), and its output is `docs/runs/2026-11-20/ltw-verdict.txt`.

### `lt` as a word in the miner on main's base: `held_lt` M falls, the control rises (c1, 2026-11-26)

The question: does `lt` as a word own part of the floor once the miner mines it, with more extras than main's
default? A is main (`acd20bd`, which has the kernel half), B is main plus lt-word's miner half (branch `ltminer`,
`2967a15`). Each arm ran at `EXTRAS_N` 319 (E0, main's default) and 5828 (E1, the old 79200-extras arm), salts 1-3,
3 loops each, counts only. Then P1 ran B's exe on A's E1 rules, held-out bands only. Pre-registered rule: pass when
the pooled `held_lt` cut at E1 is at least 20% and the control held-out M at E1 is no more than 3% worse; a cut
under 8% fails. Runs `2026-11-26-ltfloor` (E0; the machine crashed after it) and `2026-11-26-ltfloor-e1` (E1 and P1,
with E0 copied from the first run), script `docs/runs/2026-11-26/scripts/ltfloor.sh`, numbers
`docs/runs/2026-11-26/ltfloor-summary.txt`. The exes are release builds of church-bv in their own target dirs (run
`2026-11-26-ltm-build`, whose exit 101 is its `tools/runs` step failing after both exes were built); the copies run
are byte-identical to those builds (md5 `410afd66…` for A, `3fbb6cc6…` for B, checked after the run).

| arm | `held_lt` M, A | `held_lt` M, B | cut | control held-out M, A | control held-out M, B | control change |
|---|---|---|---|---|---|---|
| E0, salt 1 | 2934 | 2319 | 21.0% | 1201 | 1205 | +0.3% |
| E0, salt 2 | 2934 | 1808 | 38.4% | 1140 | 1165 | +2.2% |
| E0, salt 3 | 2934 | 1963 | 33.1% | 1145 | 1185 | +3.5% |
| E0, all | 8802 | 6090 | 30.8% | 3486 | 3555 | +2.0% |
| E1, salt 1 | 2934 | 552 | 81.2% | 808 | 963 | +19.2% |
| E1, salt 2 | 2934 | 831 | 71.7% | 830 | 969 | +16.7% |
| E1, salt 3 | 2934 | 712 | 75.7% | 838 | 962 | +14.8% |
| E1, all | 8802 | 2095 | 76.2% | 2476 | 2894 | +16.9% |

- **Verdict: fail, on the control.** The `held_lt` cut at E1 is 76.2%, well past 20%, but the control is 16.9% worse,
  on every salt, against the 3% allowed. Rules were the same in 0 of 9 loops at either size.
- **P1 equals A.** B's exe on A's E1 rules gives A's numbers exactly (held-out M 808, 830 and 838; `held_lt` 2934 a
  salt), so the kernel and checker side of B changes nothing here: both the cut and the control loss come from what B
  mines.
- **More extras widen both effects.** From E0 to E1 the cut grows from 30.8% to 76.2% (B frees 578-828 of each loop's
  1000 `lt` laws at E1, against A's 22), and the control gap grows from +2.0% to +16.9%. A's control gains more from
  the extras (3486 to 2476, -29%) than B's (3555 to 2894, -19%). The inference here, that B's lt-free inputs differ (a pool with
  `LT` in it, 63 streams sharing the window), was tested by j1 and does not hold: with A's inputs kept and `lt` laws
  added on top, the control loss stays (next section). This is the objection the miner half was parked on (decision e1 of 2026-11-21, not the E1 arm: it moves every
  lt-free baseline), here about eight times larger at E1 than at this run's E0.
- **Cost.** Training M 447 against 346 at E0 and 390 against 299 at E1; job CPU +32% at E0 (1025 s against 778 s)
  and +16% at E1 (6736 s against 5825 s). CPU is the weak number here: E0 ran 3 jobs at once and E1 one, other
  sessions' load was 20-37%, and at E1 salt 2 B used less than A (1919 s against 1958 s).
- **Limits.** Counts only, using the counting screen, which is weak on 0/1-valued pairs (`PARKED.md`, "The counting
  screen is weak on 0/1-valued pairs"); no proofs were built in this run. One law set, three salts.

### `lt` served on top of main's laws: the control still rises (j1, 2026-11-27)

The question: c1's control loss (above) could come from B's lt-free inputs differing from A's (an extras pool with
`LT` in it, 63 streams sharing the served window), or from mining with `lt` laws present at all. j1 separates the
two. A is c1's main exe (md5 `410afd66…`); C0 and C1 are one ltminer exe (`806d44a`, md5 `6658bea9…`). C0 has the
`lt` pool only and serves the 56 lt-free streams; C1 sets `LT_ON_TOP=1`, which keeps A's window and adds a window from
the 7 `lt` streams' own sequence after it (ltminer's `served_window`), and adds 728 `lt` extras a mine (7 of
56 of 5828) after A's 5828 (its `scope_extras`). All at `EXTRAS_N` 5828, salts 1-3, 3 loops each, counts
only. Run `2026-11-27-j1-ltontop` (and `2026-11-27-j1-ltontop-tests` for the branch's tests), script
`docs/runs/2026-11-27/scripts/ltontop.sh`, numbers `docs/runs/2026-11-27/ltontop-summary.txt`.

| arm | training M | control held-out M by salt | control, all | change | `held_lt` M by salt | `held_lt`, all | cut |
|---|---|---|---|---|---|---|---|
| A | 299 | 808 / 830 / 838 | 2476 | | 2934 / 2934 / 2934 | 8802 | |
| C0 (`lt` pool) | 302 | 818 / 841 / 833 | 2492 | +0.6% | 2925 / 2932 / 2933 | 8790 | 0.1% |
| C1 (`lt` on top) | 438 | 989 / 1004 / 959 | 2952 | +19.2% | 563 / 574 / 839 | 1976 | 77.6% |

- **A reproduces c1's A exactly** (M 299, held 2476, `held_lt` 8802), so the two runs compare.
- **The pool alone is neutral.** C0 moves the control by +0.6% and `held_lt` by 0.1%; it mines 0-1 `lt` rules a loop.
- **On top, the control loss stays.** C1's lt-free inputs are A's to 0.06%: of A's 107604 served and extra laws over
  the 9 loops, 60 are missing from C1's (the filter drops a few lt-free extras that are twins or skeletons of a served
  `lt` law). Yet the control is +19.2% worse, on every salt, as c1's B was (+16.9%), with the same `held_lt` cut. So
  c1's control loss is not its inputs: it comes from mining with `lt` laws present.
- **The `lt` rules cost the control nothing; the lt-free rules are the loss (m1).** C1 keeps 144-172 rules a loop, of
  which 44-61 name `lt`, leaving 95-122 lt-free ones against A's 146-188. Scored held-only with C0's exe (run
  `2026-11-27-m1-ltdrop`, script `docs/runs/2026-11-27/scripts/ltdrop.sh`, numbers
  `docs/runs/2026-11-27/ltdrop-summary.txt`): C1's rules as they are give 989 / 1004 / 959 (C1's own numbers, so the
  scoring repeats), C1's rules with every rule naming `lt` dropped give 987 / 1001 / 955 (2943, 0.3% better), and A's
  rules give 808 / 830 / 838. So dropping the `lt` rules does not recover the control: the lt-free rules C1 mines are
  fewer and different (salt 1 loop 1: 42 of A's 176 rules are among C1's 107 lt-free ones). Nine `lt` rules have an
  lt-free left side (`sub(0, -1) -> lt(0, -1)`, which rewrites lt-free terms into `lt` terms); dropping them changed
  nothing either. Its rounds are unlimited, so no rule cap forces the fewer lt-free rules; n1 finds the cap that does.
- **The candidate cap is the cause (n1).** A mine scores only the first 400 applicable candidates in candidate order
  (smallest left side first), and with `lt` laws present 118-174 of those 400 name `lt`, so as many small lt-free
  candidates never get scored. C2 is C1 plus `RULEMINER_LT_APART=1` (ltminer `f5cfa6f`, md5 `26889311…`): the cap of 400
  applies to the candidates naming `lt` and to the others apart, and the two lists merge back in candidate order. Run
  `2026-11-27-n1-ltapart`, script `docs/runs/2026-11-27/scripts/ltapart.sh`, numbers
  `docs/runs/2026-11-27/ltapart-summary.txt`; A is j1's A (cached, same exe).

  | arm | training M | control held-out M by salt | control, all | change | `held_lt` M by salt | `held_lt`, all | cut |
  |---|---|---|---|---|---|---|---|
  | A | 299 | 808 / 830 / 838 | 2476 | | 2934 / 2934 / 2934 | 8802 | |
  | C2 (`lt` apart) | 402 | 793 / 825 / 827 | 2445 | -1.3% | 243 / 305 / 306 | 854 | 90.3% |

  The control is recovered, a little better than A on every salt, and the `held_lt` cut deepens from C1's 77.6% to
  90.3%. C2 keeps 336-383 rules a loop, 170-210 of them naming `lt`, so 164-202 lt-free against A's 146-188.
  Training M rises (402 against 299) only because the training set grows: with `lt` on top each served window adds
  11-13 `lt` laws to its 100-101 lt-free ones. Re-checked law by law with each window's rules (p2, run
  `2026-11-27-p2-trainsplit`, script `docs/runs/2026-11-27/scripts/trainsplit.sh`; all 54 windows repeat the arms'
  M), C2's lt-free laws give 299, A's own number, and its `lt` laws the other 103. Cost: job CPU 13861 s against A's 6324 s (2.2x; each mine scores up to
  800 candidates), wall 1864 s against 1038 s; CPU load 12% at launch.
- **A joint cap of 800 beats A at 400, not A at 800 (p1).** C3 is C2's exe with one cap of 800 over all candidates
  (`RULEMINER_CANDIDATES=800`, no `RULEMINER_LT_APART`; run `2026-11-27-p1-cap800`, script
  `docs/runs/2026-11-27/scripts/cap800.sh`, numbers `docs/runs/2026-11-27/cap800-summary.txt`). Its mines score 800
  candidates, 276-368 of them naming `lt`, so more lt-free ones than C2's (up to 400) are scored. Control held-out M
  758 / 773 / 809 = 2340 (-5.5% against A, better on every salt; C2 -1.3%), `held_lt` 261 / 288 / 300 = 849 (90.4%),
  training M 400, job CPU 15797 s (2.5x A's). q1 runs A at 800 and finds the -5.5% is the bigger cap, not `lt`.
- **The bigger cap alone gains more, and at equal caps `lt` still costs the control (q1).** A8 is main (`6649bb5` with
  the cap made a knob, `RULEMINER_CANDIDATES`, default 400) at a cap of 800, `lt` not served; run
  `2026-11-27-q1-cap800main`, script `docs/runs/2026-11-27/scripts/cap800main.sh`, numbers
  `docs/runs/2026-11-27/cap800main-summary.txt`; A cached from j1. Every mine of both arms fills its cap (A's 18 at
  400, A8's 18 at 800).

  | arm | cap | training M | control held-out M by salt | control, all | change | job CPU |
  |---|---|---|---|---|---|---|
  | A | 400 | 299 | 808 / 830 / 838 | 2476 | | 6324 s |
  | A8 | 800 | 285 | 676 / 693 / 699 | 2068 | -16.5% | 12601 s (2.0x) |
  | C3 (`lt` on top, joint) | 800 | 400 | 758 / 773 / 809 | 2340 | -5.5% (+13.2% against A8) | 15797 s |

  A8 keeps 338-422 rules a loop against A's 146-188; its `held_lt` M is A's 8802 (no `lt` rules). So C3's gain over A
  is the cap's, and against A8 `lt` on top still costs 13.2%: a joint cap of 800 leaves 432-524 slots to lt-free
  candidates against A8's 800, the displacement n1 found at 400. Capped apart at 400 (C2, up to 400 lt-free candidates
  as A scores) the cost is about nothing (-1.3%); capped apart at 800 is not run.
- **o1 repeats n1 (q2).** C4 (ltminer `ac05c62`: the cap applies to each group of candidates naming the same words on
  top, `miner::capped`; `LT_ON_TOP=1`) against C2 (cached), same run: rules the same in 9 of 9 loops, training M 402,
  control 2445 and `held_lt` 854 in both, walk counts equal. Its mines score 700-800 candidates, 300-400 naming `lt`.
- **Capped apart at equal caps, `lt` costs the control nothing (s1).** C5 is C4's exe at a cap of 800 a group (up to
  800 lt-free and 800 `lt` candidates), against A8 (main at 800, cached from q1); run `2026-11-27-s1-capsweep`, script
  `docs/runs/2026-11-27/scripts/capsweep.sh`, numbers `docs/runs/2026-11-27/capsweep-summary.txt`. Control held-out M
  696 / 657 / 711 = 2064 against A8's 2068 (-0.2%, better on 1 of 3 salts), `held_lt` 781 against 8802 (a 91.1% cut),
  training M 386 (its `lt` laws included) against 285. The cost is work: 242.2 G matches against A8's 94.6 G (2.6x;
  7.3x A's), walk 3.4x; 600-659 rules a loop, 217-278 naming `lt`. Job CPU is not compared: C5 ran 2 arms at once, A8 one.
- **Main's cap binds at 5828 extras and levels off by 1200 (r1).** Main (`29be459`) against A, same run, 2 arms at
  once, so work counts stand in for CPU:

  | extras a mine | cap | training M | control held-out M by salt | control, all | change | matches |
  |---|---|---|---|---|---|---|
  | 5828 | 400 (A) | 299 | 808 / 830 / 838 | 2476 | | 33.4 G |
  | 5828 | 800 (A8, q1) | 285 | 676 / 693 / 699 | 2068 | -16.5% | 94.6 G (2.8x) |
  | 5828 | 1200 | 281 | 670 / 620 / 667 | 1957 | -21.0% | 152.9 G (4.6x) |
  | 5828 | 1600 | 281 | 649 / 631 / 666 | 1946 | -21.4% | 198.1 G (5.9x) |
  | 319 (main's default) | 400 | 346 | 1201 / 1140 / 1145 | 3486 | | 1.88 G |
  | 319 | 800 | 344 | 1230 / 1140 / 1132 | 3502 | +0.5% | 2.12 G (1.13x) |

  At 5828 every mine fills a cap of 400 or 800, 15 of 18 fill 1200 and 9 of 18 fill 1600. At 319, 10 of 18 mines fill 400 and none
  passes 585 at 800, so the larger cap scores a few more candidates and changes nothing. The cap matters only once
  extras are large, and from 800 to 1200 it buys 5.4% more for 1.6x the work, from 1200 to 1600 0.6%.
  So the default cap is 800 from t1 (2026-11-27, `the_candidate_cap_defaults_to_800`): main's baselines at 319 extras move
  by about 0.5% of control M and 13% of matches; runs before it at the default mined at 400.
- **At main's default extras, `lt` on top costs the control about 1% and cuts `held_lt` 28% (u1).** C4's exe with
  `LT_ON_TOP=1` and no `EXTRAS_N` (319 a mine), at caps of 400 (CD) and 800 (CD8) a group, against main at the same
  caps (AD, AD8, cached from s1); run `2026-11-27-u1-lt319`, script `docs/runs/2026-11-27/scripts/lt319.sh`, numbers
  `docs/runs/2026-11-27/lt319-summary.txt`:

  | cap | arm | control held-out M by salt | control, all | change | `held_lt` | matches |
  |---|---|---|---|---|---|---|
  | 400 | AD | 1201 / 1140 / 1145 | 3486 | | 8802 | 1.88 G |
  | 400 | CD | 1221 / 1183 / 1131 | 3535 | +1.4% (worse on 2 of 3) | 6288 (-28.6%) | 3.03 G (1.61x) |
  | 800 | AD8 | 1230 / 1140 / 1132 | 3502 | | 8802 | 2.12 G |
  | 800 | CD8 | 1241 / 1150 / 1141 | 3532 | +0.9% (worse on 3 of 3) | 6301 (-28.4%) | 3.37 G (1.59x) |

  The `lt` share a mine is served is the `lt` streams' share of its extras (`streams::lt_share`, 7 of every 56, so 39 laws
  at 319 against 728 at 5828), which is why the cut is 28% here and 91% at 5828. No mine fills its `lt` group
  (96-122 `lt` candidates at either cap), so the cap is not what costs the control here; the 0.9% comes from
  scoring `lt` candidates (w2 below: with none scored it goes). 147-201 rules a loop, 28-43 naming `lt`.
- **After the merge (v1): scoring `lt` candidates is the 0.9%, and 728 `lt` extras give the 5828 cut at 319 for 26x the
  work (w1, w2).** Main `328a604` at 319 extras and a cap of 800; run `2026-11-27-w1w2-ltextras`, script
  `docs/runs/2026-11-27/scripts/ltextras.sh`, numbers `docs/runs/2026-11-27/ltextras-summary.txt`:

  | arm | against | control held-out M by salt | control, all | change | `held_lt` | matches |
  |---|---|---|---|---|---|---|
  | AD8 (main `29be459`) | | 1230 / 1140 / 1132 | 3502 | | 8802 | 2.12 G |
  | M0 (no switch) | AD8 | 1230 / 1142 / 1132 | 3504 | +0.06% | 8802 | 2.26 G (1.07x) |
  | MC (`LT_ON_TOP=1`) | CD8 (C4) | 1241 / 1150 / 1141 | 3532 | identical | 6301 | 3.37 G |
  | MW2 (`LT_ON_TOP=1`, `RULEMINER_TOP_CANDIDATES=0`) | AD8 | 1230 / 1137 / 1129 | 3496 | -0.2% | 8774 | 2.61 G (1.23x) |
  | MW1 (`LT_ON_TOP=1`, `LT_EXTRAS_N=728`) | AD8 | 1185 / 1119 / 1169 | 3473 | -0.8% | 828 (-90.6%) | 54.4 G (25.7x) |

  - **The merge is not fully opt-in.** M0 differs from AD8 in 6 of 9 loops: the merged pool has `lt` among its
    operators and `lt` roots whatever `LT_ON_TOP` says (`miner/candidates.rs`, `Pool`), so a plain run mines 0-2 `lt`
    rules a loop (`sub(0, -1) -> lt(0, -1)` and the like, `lt(0, -1)` as the constant 1). Control +0.06%, matches 1.07x.
  - **MC repeats C4 exactly** (rules same in 9 of 9): the merge and w1/w2's defaults keep o1's code.
  - **w2: the 0.9% comes from scoring `lt` candidates.** With the `lt` laws served and no candidate naming `lt` scored,
    the control is -0.2% (better on 2 of 3 salts, equal on 1), `held_lt` is unchanged and training M rises to 535 (the
    `lt` laws stay unsolved). No mine fills either cap, so the `lt` rules hurt by what they rewrite, not by slots.
  - **w1: the cut transfers, the cost does not shrink.** 728 `lt` extras a mine at 319 plain extras cut `held_lt` 90.6%
    (5828's 91.1%) with the control -0.8% (better on 2 of 3), but 321-375 `lt` candidates a mine and 212-267 `lt` rules
    a loop (of 362-453) cost 25.7x AD8's matches, walk 33.8x, job cpu 10908 s against 578 s, against C5's 2.6x at 5828.
  - **x1 makes the merge opt-in.** The pool now offers the words on top only (`miner/candidates.rs`, `Pool`, built from
    `top_words`). Run `2026-11-27-x1-ltpool` (main `161880b`, script `docs/runs/2026-11-27/scripts/ltpool.sh`, numbers
    `docs/runs/2026-11-27/ltpool-summary.txt`): with no switch, X0 against AD8 has the rules the same in 9 of 9 loops,
    control 3502 and no rule naming `lt`; with `LT_ON_TOP=1`, XC against MC has the rules the same in 9 of 9 loops.
- **Cost.** Job CPU 6129 s against A's 6324 s (C0 6512 s); other sessions' load was 56% at launch, so CPU is weak here.
- **Limits.** Counts only, the same screen as c1. The committed `held_lt` file was drawn against c1's 63-stream served
  set; with `lt` on top, 1 of its 1000 laws is a twin of a served law (`held_lt_twins_of_lt_on_top`), too few to matter.

### Where a mine's scoring work goes, and how much of it is cut (y2 to l2, 2026-11-27 to 11-30)

w1's 728 `lt` extras a mine (above, "After the merge (v1)") cost 26x the matches. These items find where that work
goes and cut it; the cuts apply to every mine, with `lt` on top or not. Each names its own run.

- **y2: w1's 26x is the mine's scoring, not the served rules.** Matches while serving rise only 35.3 M to 38.8 M
  (+10%); while mining they rise 2.08 G to 54.3 G. A candidate is already scored only on the laws whose trace it can
  touch (`affected`, `miner/rounds.rs`), so the cost is scorings x laws a scoring x work a law, per mine (18 mines
  an arm): rounds 73 to 208 (2.85x, one rule a round) at 279 to 648 scorings a round (2.32x), so 20 k to 135 k
  scorings (6.7x); 10.7 to 29.4 laws a scoring (2.75x), so 216 k to 3.97 M law evaluations (18.4x); and 556 to 760
  matches a law evaluation (1.37x). Join searches rise 25x (0.15 M to 3.82 M a mine) and 463 of the 466 s they take
  are failed searches. No few rules carry the cost: it grows with every `lt` law served.
- **z1: taking several rules a round does not cut the cost.** `RULEMINER_BATCH` adds, after a round's winner, every
  scored candidate with a gain on laws none taken touches (`miner/rounds.rs`, `disjoint_batch`, deleted in 21e7694 by decision a1). Run `2026-11-27-z1-batch`
  (main `0846a32`, script `docs/runs/2026-11-27/scripts/batch.sh`, numbers `docs/runs/2026-11-27/batch-summary.txt`):
  off, Z0 has the rules of X0 in 9 of 9 loops. On, a round rarely has a second taker: 11 batch rules in 1275 rounds on
  a plain run (ZB, control 3490 against 3502, matches -2.9%) and 46 in 3672 on w1's `lt` extras (ZW: rounds -2.2%,
  matches -1.2%, control 3416 against 3473, `held_lt` 993 against 828). A round scores only the candidates whose bound
  reaches the best gain so far, and those that gain mostly touch the winner's laws, so the rounds factor stays.
- **c1: most scorings gain nothing, a seeded memo does not pay, and the failed searches are half the mine.** A probe
  (run `2026-11-28-c1-joinprobe`, patch `docs/runs/2026-11-28/patches/joinprobe.patch` on c4d4962, script
  `docs/runs/2026-11-28/scripts/joinprobe.sh`) reruns MW1's salt 1 mine 0 (243 rules) alone: with the probe off and on,
  the chosen rules and the join's counts (6355049 searches, 90469 met) equal the saved log's. 154175 of its 197084
  scorings (78%) gain nothing and take 4.55 M of its 6.52 M scored law evaluations (70%); rescored on the main thread
  (every 16th, 12441), they take 84% of the scoring time and 81% of the searches. Seeding each scoring with the last
  evaluation's memo, cut to what the candidate cannot touch (`RewriteMemo::filtered`), gives every gain unchanged (12441
  of 12441) but cuts searches only 5.7% and scoring time 18%, and the cut costs 9.4 s to save 4.3 s; that suggests (not measured) a candidate's searches are mostly new pairs, made by its
  own rewriting. A samply profile with debug info of the mine with the probe off (826 k busy samples; 7.6% of stacks cut
  at the frame limit, so callers read up to that low) puts `join_search` at 49.9% of the mine: `join_walk` 46.2%, of it
  the step callback 24.4% (`subst_pat` 7.5%, `subst_sig` 4.2%, its own code 9.5%), `match_pat` 5.3% and the pattern
  index 5.8%; `rewrite` under `rewrite_plan` is 17.5%, `RuleTable::new` (a rule table built per scoring,
  `Rules::with_mined`) 4.9%, and the winners' proofs (`Prover::holds`) 7.0%. With 99% of searches failing (98.6% of
  the count, 99.5% of their time), failed searches are about half the mine's CPU.
- **e1: a tighter gain bound cuts 4.5% of the candidates that reach the winner's gain, and 0.3% of their laws.** A
  read-only survey (each claim checked by two skeptics) found one tightening argued to keep every winner: a straggler
  that a candidate reaches only through a join step (its left side matches no rewriting item it would come before)
  cannot change size, since size comes from `normal`'s rewrites alone and the join neither rewrites nor spends their
  budget, so its size drops out of the bound and its 1000 stays. The argument is read from the code, not tested. A replay
  of c1's mine (run `2026-11-28-e1-boundprobe3`, patch `docs/runs/2026-11-28/patches/boundprobe.patch` on b576155,
  script `docs/runs/2026-11-28/scripts/boundprobe.sh`) counts, in each round with a winner (259 of 260), the candidates
  not yet chosen whose bound reaches the winner's gain. No scored gain exceeds the tightened bound (0 of 197084; the
  candidates it newly excludes are never scored, so this checks only the others), and the chosen rules equal the saved
  log's. 196211 candidates reach the gain with today's bound and 187337 with the tightened one (-4.5%), touching 5790665
  and 5771154 laws (-0.3%). With every size term dropped, which is no bound but a ceiling for any size tightening (a lower
  bound on normal forms, a size pass before the join), 145662 (-25.8%) and 5704429 laws (-1.5%). The candidates cut touch
  2.2 laws each (1.7 at the ceiling) against 29.5 on average; probably the 1000 per affected uncovered straggler keeps the
  costly ones above the winner, so only knowing which stragglers a candidate cannot fix, or a cheaper scoring, would
  reach them (inference; laws touched stand in for cost, not timed). Not built.
- **g1: an exact early cut saves 2-4% of the scorings' join terms; a lower visit cap saves far more and loses meets.** A
  probe (run `2026-11-28-g1-cutprobe`, patch `docs/runs/2026-11-28/patches/cutprobe.patch` on 06dbeff, script
  `docs/runs/2026-11-28/scripts/cutprobe.sh`) on the same mine, its chosen rules and join counts equal to the saved log's,
  counts two cuts without making either. The exact one, the floor abort, stops a candidate's scoring once its laws
  scored so far plus the bound's potentials of the rest fall below the chunk's floor: simulated on all 197084 scorings,
  no aborted candidate had a gain at the floor, and the terms its joins reach after the abort point are 9.7 M of 510.4 M
  (1.9%), or 19.3 M (3.8%) with every size known first, although it aborts 40% (74%) of the candidates: it fires only near
  their last laws. The inexact one is a lower visit cap for scoring. The join's visit cap enters only its loop test,
  so a search at a lower cap is a prefix of the search at 100, and the counts follow from one run. On the scoring workers
  (552 M terms reached by failed searches, 90309 met) a cap of 70 cuts the failed searches' terms 24% and loses 11.5% of
  the meets; 50 cuts 42% and loses 22%; 30 cuts 61% and loses 50%. The meets lost are what makes it inexact: a candidate
  whose gain needs one is missed, so it needs the held-out and loop gate, not an A/A.
- **g3: no cheap exact test that a candidate cannot fix a straggler.** A read-only survey (two skeptics) found only
  narrow exact tests. A test that reads only the base trace sees where a candidate first diverges, which is `affected`,
  not whether the diverged rewriting closes the law, which is what scoring computes. The two broader ideas are inexact.
  Reusing a law's verdict across rounds misses joins the grown store would now serve. A candidate touching one failing
  operand can still fix the law, because a shorter rewriting leaves step budget for the other operand.
- **j1: serving a scoring's table as one rule over its worker's table for the round, not a rebuild, does 7.6% more
  work.** `Rules::plus` (branch `overlay`, kept as `docs/runs/2026-11-28/patches/overlay.patch` on f126bf5) builds each
  scoring worker's table once a round and gives a candidate that table plus its one rule, merged at its `run_order`
  position, where main builds a whole `RuleTable` per scoring (`Rules::with_mined`, 4.9% of the mine in c1's profile).
  It is exact: the gate (run `2026-11-28-j1-ovgate2`, script `docs/runs/2026-11-28/scripts/ovgate.sh`, salts 1-3) gave
  rules same in 9 of 9 loops with and without w1's env, walk counts equal and op counts (term construction) 1.07% and
  0.62% lower. On w1's mine 0 as one process (script `docs/runs/2026-11-28/scripts/icmine.sh`, patch
  `docs/runs/2026-11-28/patches/icmine.patch`, large pages off, pinned to one CPU; run `2026-11-28-j1-icmine-count`) it
  retired 2578.7-2579.0 G instructions against main's 2396.3-2396.7 G (order C P P C): 7.6% more, against a 0.02%
  spread. Samply profiles of both (runs `2026-11-28-j1-icmine-prof`, `2026-11-28-j1-icmine-prof2`) show the rebuild's
  frames gone (`rule_weight`, `occurrences`: 2.4% of main's samples) and more in `join_walk` (3.3% of samples against
  2.0%), in an unresolved frame `fun_1c010` (3.2% against 1.2%) and in lookup frames not in main's top 40
  (`mem::replace` 1.2%, `rules::class` 0.9%, `PatIndex::get` 0.5%): the merged lookups cost more per step than the
  rebuild costs per scoring. The two profiles' sample totals do not compare (main's ran beside builds). Not merged;
  `PARKED.md`, "Scoring's rule table as one rule over the worker's table".
- **i1: a scoring visit cap of 50 halves the mine's join steps with w1's env and holds M and held-out M (salts 1-6),
  for 7-19% less job CPU.** `RULEMINER_SCORE_VISIT` (merged as the default in 44b0c00 by decision m1, `miner/rounds.rs#score_visit`; gated as 1e0c730 on f126bf5: `Job::visit`, set on the scoring workers only;
  the round's evaluation and the winners' proofs keep 100) was gated against main's exe (run `2026-11-28-i1-scgate2`,
  script `docs/runs/2026-11-28/scripts/scgate.sh`, salts 1-3, JOBS=2). At 100 it is main: rules same in 9 of 9 loops.
  Without env, cap 70 gave M 342 and held-out M 3557 against 344 and 3502 (walk -30%, match -23%, op -16%); cap 50 gave
  343 and 3562 (walk -49%, match -37%, op -27%). With w1's env (`LT_ON_TOP=1`, `LT_EXTRAS_N=728`), cap 70 gave M 446 and
  held-out M 3432 against 445 and 3473 (walk -35%, match -27%, op -22%); cap 50 gave 444 and 3421 (walk -57%, match
  -45%, op -38%), held-out lower in all three salts (by 11-26). So g1's lost meets do not reach the result: the rules
  change, M holds within 2 and held-out M within 1.7% either way, against per-salt swings of up to 4%. Job CPU fell from
  22780 s to 9632 s at cap 50, but the controls were cached from earlier runs and the arms ran at 72% machine load, so
  that ratio is direction only; the work counts carry the verdict. Salts 4-6 (run `2026-11-28-l3-scgate`, cap 50 only,
  fresh controls at 6% machine load) reversed the w1 sign: held-out M 3419 against 3315 (higher in all three salts), M
  453 against 449; without env 3559 against 3359, M 349 against 345. Over salts 1-6, cap 50 gives held-out M 6840
  against 6788 (+0.8%) with w1's env and 7121 against 6861 (+3.8%) without, so the earlier -1.5% was salt noise. Job CPU
  on the quiet run fell only 19% with w1's env (8395 s against 10415 s) and 7% without (450 s against 485 s), against
  walk cuts of 57% and 50%. On one mine alone the gap shrinks (m3, run `2026-11-28-m3-icmine`, script
  `docs/runs/2026-11-28/scripts/icmine_m3.sh`): w1's mine 0 at cap 50 (main at 21623f5) retired 1511.7-1512.0 G
  instructions against cap 100's 2397.3-2397.9 G (order C N N C, spread 0.02%), 37% fewer, near the op and match cuts
  (38%, 45%), in 78 s of wall against j1's 112 s. Its samply profile is flat like cap 100's: no new hot frame, the join's
  shares a little lower and the per-scoring table rebuild's (`rule_weight`, `occurrences`) 3.2% against 2.4%. So walk
  falls further than work because a join step is only part of a scoring's cost, and the gate's smaller CPU drop is not
  explained by this mine: its mines ran two arms at a time (JOBS=2, about 12 busy threads), and mine 0's wall on the same loop-1
  input went -20%, +22% and -20% between arms in salts 4-6. Counting the gate's own loop-1 W50 mines (p2, run
  `2026-11-29-p2-icgate`, script `docs/runs/2026-11-28/scripts/icgate.sh`; each mine rebuilt from the gate's saved law
  file and base, one exe with `RULEMINER_SCORE_VISIT=100` for the control, both arms' s4 mine 1 reproducing the saved
  rules) gives 7290 G at cap 50 against 10133 G, 28% fewer: mine 0 -32%, -22%, -33% and mine 1 -33%, -19%, -26% over
  salts 4-6, on CPUs 0-5 (A/A spread 0.10%, run `2026-11-28-p1-icount-aa`). So the gate's mines do 28% less work, not
  37% (w1's mine 0 saves more than these). Loop 2's mines save more (y4, run `2026-11-29-y4-loop2count`, script
  `docs/runs/2026-11-29/scripts/loop2count.sh`, the same recipe with s4's loop-2 mines 0 and 1 reproducing the saved
  rules): 6408 G against 9713 G, 34% fewer; mine 0 -40%, -41%, -34% and mine 1 -20%, -29%, -15% over salts 4-6. Counting the gate's whole W50 sweeps (q2, run `2026-11-29-q2-icsweep2`,
  script `docs/runs/2026-11-28/scripts/icsweep.sh`; main with large pages off, the gate's sweep recipe, every loop's
  rules equal to the gate's) gives 21288 G at cap 50 against 31263 G, 32% fewer (salts 4-6: -32%, -33%, -30%), against
  job CPU's -23%, -19%, -17%. So the gap is not work, which falls more over the whole sweep than in loop 1: cap 50's
  CPU time per retired instruction was 18% higher in the gate (0.394 against 0.333 ns). Timing salt 4's sweep one arm
  at a time (r1, run `2026-11-29-r1-timesweep3`, script `docs/runs/2026-11-29/scripts/timesweep.sh`; q2's exe, 3
  alternated rounds on a quiet machine, every run's rules equal to the gate's) splits it: job CPU 1620 s at cap 50
  against 2208 s (median; B won 3/3, B/A 0.734), wall 229 s against 293 s (0.781). Per instruction that is 0.236
  against 0.217 ns, 9% more at cap 50 alone, against 14% in the gate's salt 4 (0.320 against 0.281 ns): about 3/5 of
  the gap is cap 50 alone and 2/5 the JOBS=2 contention, which also cost both arms about 30% more CPU per
  instruction than running alone. That 9% is not cycles per instruction, at least in w1's mine 0: sampling its
  retired instructions and cycles per function (u2, run `2026-11-29-u2-ipcprof`, script
  `docs/runs/2026-11-29/scripts/ipcprof.sh`; the Samply task's `pmcprof` mode, a stack every 4e6 instructions and
  every 4e6 cycles, CPUs 0-5, both arms' rules equal to j1's and m3's) gives cap 50 0.63 of the instructions and
  0.61 of the cycles, CPI 0.994 against 1.028 (3% lower). Split by function (`ipc_split.py`), the mix moves +0.118
  CPI (`join_walk`, the highest-IPC function at 1.67, falls from 31% to 21% of instructions, and the table rebuild,
  allocation and term building grow) and every function's own rate moves -0.152 (mostly allocation, `rewrite_memo`
  and term interning, at higher IPC). So r1's extra CPU per instruction is time per cycle (clock frequency,
  unmeasured here) or the sweep's other mines, not a worse instruction mix (inference; a `pmcprof` of salt 4's sweep
  would tell). In salt 4's own mines it is the mix (y3, run `2026-11-29-y3-pmcmines`, script
  `docs/runs/2026-11-29/scripts/pmcmines.sh`: the same sampling on r1's code, f6b3d89, over loops 1 and 2, mines 0
  and 1, all eight runs' rules equal to the gate's). Summed over the four mines, cap 50 retires 0.674 of the
  instructions in 0.758 of the cycles, CPI 1.190 against 1.057 (+12.5%), and the split is all mix (+0.133, rate
  -0.001). Again `join_walk` (IPC 1.79) falls from 31% to 20% of instructions, while allocation, term building and
  the table rebuild (`rule_weight`, `occurrences`, `RuleTable::sorted`, which w1 removes) grow. The mix term is
  positive in every mine (+0.08 to +0.21). The per-mine rate terms are not: two runs read about 0.5 CPI high, cap
  100's loop-1 mine 0 and cap 50's loop-2 mine 0 (CPI 1.46 and 1.68 against 0.88-1.01 for the other mine-0 runs),
  with the extra cycles spread over allocation, thread-locals, `memcpy`, `Cells::find` and the kernel. Since that hit
  one run in each arm, it reads as load from other sessions rather than the cap (inference). A rerun of the four
  mine-0 runs supports that (b3, run `2026-11-29-b3-pmcmines0`, same script with each recording's total CPU load
  logged, the run's own 37.5% included). At 77-90% load, all four read CPI 1.25-1.65. The mix terms stayed positive
  (+0.17 and +0.24), while the rate terms moved (-0.21 and -0.12). So on this machine a mine's CPI moves by up to 75%
  with load, the mix term holds its sign, and per-function rates need a quiet machine. A third run of all eight (d1,
  run `2026-11-30-d1-pmcmines-quiet`, started once total load had stayed under 15% for 30 s) met 49-90% load again
  from other sessions arriving mid-run. Its mix terms are again positive in every mine (+0.07 to +0.11, +0.089
  summed), and each rate term follows which arm recorded under more load: +0.13 and +0.49 where cap 50's recording
  was the busier (79 against 53%, 89 against 72%), -0.08 where cap 100's was (90 against 74%), and +0.006 in the one
  pair at near-equal load (58 against 49%), where the whole rise (+0.090) is mix. So per-function rates are read
  from pairs at near-equal load, not from a quiet window, which other sessions fill within minutes. The two outliers
  cancel in y3's sum. So cap 50's extra CPU per instruction is the work it keeps: it cuts the
  join's cheap walking more than the rest. That also reconciles w1's mine 0 (u2), where a lower rate outweighed the
  same mix shift.
- **x1: one scoring's table build over a mean scoring's 133 mined rules retires 0.53 M instructions.** An ignored test
  (run `2026-11-29-x1-tableprobe3`, patch `docs/runs/2026-11-29/patches/tableprobe.patch` on afb9e4c, script
  `docs/runs/2026-11-29/scripts/x1probe.sh`; icount, 3 runs an arm on CPU 4, spread at most 0.04%) builds
  `Rules::with_mined` 1000 times over the first k of j1's 243 chosen rules: 0.098 M a build at k 0 (the 54 fixed rules
  and the join's tail laws), 0.532 M at 133 and 0.942 M at 243, so about 3.3-3.5 k per mined rule, rising a little with
  k. That is the survey's estimate (0.58 M) from the cap-50 profile's 7.6% `with_mined` share.
- **A scoring's table as the round's table plus one rule: 8.2% less work, rules unchanged (w1).** Each scoring
  worker installs the round's table once a pick (`miner/rounds.rs#round_rules`, the base and chosen rules), and a
  candidate's scoring gets that table with its one rule inserted (`rewrite/rules.rs#plus`): the rule at its stable
  `run_order` place, its rule and join index entries added and the later ones shifted, its join steps spliced in at
  the place `join_from` keeps for it. The table is the one `with_mined` builds, field for field
  (`a_rule_added_to_a_table_gives_the_table_built_with_it`, with and without ablation), so unlike j1's overlay the
  lookups are main's and cost the same per step. Gate (run `2026-11-29-w1-gate`, script
  `docs/runs/2026-11-29/scripts/w1gate.sh`; B = afb9e4c, W = B with the change, both with `icmine.patch` and large
  pages off): w1's mine 0 chooses the same rules as m3's mine at cap 50 (242) and j1's at cap 100 (243) in both arms,
  and at cap 50 W retires 1391.0-1392.5 G instructions against B's 1515.4-1515.7 G (order B W W B, CPUs 0-5), 8.2%
  fewer: a little more than the profile's 7.6% `with_mined` share, the allocation of a whole table included. A samply
  profile of W's mine (y2, run `2026-11-29-y2-w1prof`, script `docs/runs/2026-11-29/scripts/w1prof.sh`, rules as m3's;
  exact frame shares from a rebuild of the same exe whose self table matched, run `2026-11-29-y2-frames`) has no new hot
  frame: `rule_weight` and `occurrences` (3.2% before) are gone, and `RuleTable::plus` is 1.74% of the samples, 1.1% of
  it the copy of the round table (`clone`) and 0.2% the index insert and shift. Of the leaves, allocation rises most
  (`_mi_page_malloc_zero` 4.6% against 2.7%), then hash probes (`_mm_movemask_epi8` 5.0% against 3.8%) and term `eq`
  (3.8% against 2.7%), while `match_in` falls (3.8% against 4.3%); the two profiles' sample totals do not compare (other
  sessions' load). Timed (y1, run `2026-11-30-e2-y1-w1time2`, script `docs/runs/2026-11-29/scripts/w1time.sh`: salt
  4's W50 sweep at cap 50, P = afb9e4c, W = 3446fd0, large pages off, one round, P then W, under `run.ps1 -Timed` at
  10.5% load, every loop's rules equal to the gate's), W's job CPU is 1350 s against P's 1541 s (-12.4%) and its wall
  196 s against 216 s (-9.4%). Two more rounds in both orders (h1, run `2026-11-30-h1-y1-w1time`, same script and
  conditions at 11.2% load) repeat it: W - P job CPU -183.8 and -186.2 s (-12.1%; W first -186.2, second -183.8, so
  running second costs W about 1 s) and wall -19.1 and -19.9 s (-9.0%), P's job CPU 1533-1541 s over all three
  rounds. The sweep's own count (i1, run `2026-11-30-i1-swcount`, script `docs/runs/2026-11-30/scripts/swcount.sh`:
  the same exes with `docs/runs/2026-11-30/patches/envsub.patch`, which lets the counting task pass the sweep its
  settings, one sweep per arm in the order P W W P on CPUs 0-5, all three processes summed, every loop's rules equal to
  the gate's) is 5899.6 G instructions for W against 6847.2 G for P (-13.8%; P 6856.1 and 6838.4 G, W 5909.6 and
  5889.5 G). So the cut is fewer instructions: it is larger than the 12.1% in job CPU, which leaves W about 2% more
  CPU per instruction, and larger than the 8.2% counted on w1's mine 0. Where that 2% goes (j3, run
  `2026-11-30-j3-pmcpair`, script `docs/runs/2026-11-30/scripts/pmcpair.sh`: the sweep's six mines, which carry its
  instructions, each profiled alone under pmcprof with the same exes plus `icmine.patch`, P and W back to back at
  matched load, 33-44%): summed, W runs 0.861 of P's instructions and 0.881 of its cycles (i1's count 0.862, y1's job
  CPU 0.879), so CPI rises 0.8311 to 0.8505, mix +0.0112 and rate +0.0083. Mix is positive in all six mines: the work
  w1 removes (`RuleTable::sorted`, `Term::occurrences`, `rule_weight`, term `cmp`) was cheaper per instruction than
  what remains. The rate term changes sign between mines except for one function, `vcruntime140.dll` (memory copies),
  whose IPC falls in every mine (0.72-0.79 to 0.50-0.66), +0.0055 of the summed rate. The copies' callers (l2, run
  `2026-11-30-l2-memmove`, scripts `docs/runs/2026-11-30/scripts/memmove.sh` and `callers.sh`: W's l2m1 under pmcprof
  with stacks, each copy sample's first four church-bv frames; copies are 3.7% of its cycles) are mostly not the
  insert's shift: `RuleTable::plus`'s `self.clone()` of the round's table takes 1180 of 4767 copy cycles on 153 of 1929
  copy instructions (about 7.7 cycles per instruction against 2.5 for all copies), its `Vec::insert`s 92, and the
  reallocation of the cloned rule vector the insert then grows (a clone has no spare capacity) 137 more; together about
  1.1% of the mine's cycles. The other copies are spread: `JoinEq` splices in the join (442 counting their
  reallocations), hash-table probes, `ValueMemo::first_difference` and vector growth elsewhere.

### `lt` on top recounted on today's main: the cost is still about 22x (f6, 2026-12-06)

w1 and u1 (above) counted `lt` on top on main `29be459`/`328a604`, with a scoring visit cap of 100. Main has since moved to
a cap of 50, the round table and the cleanup's lazy stream filter and join arena, so those counts were stale. Run
`2026-12-06-f6-ltrecount2`, script `docs/runs/2026-12-06/scripts/ltrecount.sh`, table by
`docs/runs/2026-12-06/scripts/ltrecount_table.py`, numbers `docs/runs/2026-12-06/ltrecount-summary.txt`. One exe built
from `crates/` as of `96bf6f2`, run three ways at the default cap of 800 candidates, salts 1-3, counts only (not timed), one
arm at a time, pinned to 4 CPUs (mask 451): A (no switch), U (`LT_ON_TOP=1`, the default 319 extras) and B
(`LT_ON_TOP=1`, `LT_EXTRAS_N=728`). 0 of 6 arms failed in each gate; peak commit of the whole run 5597 MB. Held-out M and
`held_lt` are summed over salts and loops, the ratios are against A.

| arm | `held_lt` M | control held-out M | walk | match | op | job cpu | rules (9 loops), naming `lt` |
|---|---|---|---|---|---|---|---|
| A | 8802 | 3562 | 0.19 G | 1.34 G | 0.52 G | 659 s | 1351, 0 |
| U | 6367 (-27.7%) | 3503 (-1.7%, better on 3 of 3 salts) | 0.35 G (1.81x) | 2.05 G (1.54x) | 0.79 G (1.51x) | 1016 s (1.54x) | 1622, 308 |
| B | 824 (-90.6%) | 3421 (-4.0%, better on 3 of 3 salts) | 5.53 G (28.5x) | 30.0 G (22.5x) | 8.39 G (16.1x) | 6806 s (10.3x) | 3674, 2191 |

| salt | U `held_lt` cut | U control | U matches | B `held_lt` cut | B control | B matches | B walk |
|---|---|---|---|---|---|---|---|
| 1 | -21.4% | -0.2% | 1.61x | -92.2% | -5.4% | 25.7x | 30.3x |
| 2 | -28.9% | -0.5% | 1.51x | -89.7% | -1.5% | 22.5x | 29.5x |
| 3 | -32.7% | -4.2% | 1.50x | -90.0% | -4.8% | 19.8x | 26.2x |

Against the old counts (w1 and u1, A = AD8 at 800):

| | old (w1, u1) | now (f6) |
|---|---|---|
| U `held_lt` cut | -28.4% | -27.7% |
| U control | +0.9%, worse on 3 of 3 | -1.7%, better on 3 of 3 |
| U matches | 1.59x | 1.54x |
| B `held_lt` cut | -90.6% (828) | -90.6% (824) |
| B control | -0.8% | -4.0% |
| B matches / walk | 25.7x / 33.8x | 22.5x / 28.5x |
| B job cpu | 10908 s against 578 s (18.9x), 2 arms at a time | 6806 s against 659 s (10.3x), one at a time on 4 CPUs |

- **"Well under 26x" did not change.** B's matches fell to 22.5x (19.8-25.7x by salt) and walk to 28.5x, because the cap of
  50 cut both arms' work, B's more (B 54.4 G to 30.0 G matches, -45%; A 2.12 G to 1.34 G, -37%): exactly i1's cap-50 cuts above
  (-45%, -37%, with its M 444 and 3421 and 343 and 3562), so the later cleanup added nothing to the match counts. Job CPU
  fell from 18.9x to 10.3x, but job CPU was taken on 4 CPUs at another load, so only the counts are firm (a timed A/B
  ran on salts 1 to 3 on 2026-12-10: the f4 and h3 bullets of the b3 section, last in this file). B serves 763-800 `lt` candidates in a loop's first mine and 293-378 in its second,
  and mines 2191 `lt`-naming rules in 9 loops (712-752 a salt, in 1213-1239), so the cost is still the scoring of
  `lt` candidates over the `lt` laws (y2), now at about 22x the matches.
- **The control does not rise on salts 1-3.** At the default extras (U) it is -1.7% where u1 had +0.9%, and B is -4.0% against
  -0.8%. A's own control rose to 3562 from 3502 (main's changes), so both cuts read larger than before; the sign held
  on 3 of 3 salts for each. The `held_lt` cuts are unchanged to 0.7 points.
- **Limits.** No A/A run (the template has none; the gate's counts repeated to a few ppm in w1's MC against CD8). Pinned to
  4 CPUs, counts only, so job CPU and wall are not comparable to w1's. The exe is the one commit's; the `lt` share a
  mine is served is unchanged (`streams::lt_share`).

### The law key sorts commutative children at every node: neutral on the default mine, and `held_lt` at size 11 runs short (m1, 2026-12-06)

`twin_key` (`crates/church-bv/src/search.rs`) now makes each side's children canonical and then sorts the operands of
every `add`, `and`, `or` and `xor` node, the root's too for the key; a law whose sides differ only by commutation below
the root is trivial, a swap at the root is still a law. The old key left a swap unsorted at any node with an `lt` below
it (the class table's representatives hold no `lt` under an operator) and below the root's children in terms larger
than the table. Counted before the change (run `2026-12-06-law-key-b1b`, patch
`docs/superpowers/spikes/2026-12-06-law-key-b1-count.patch`): `held_lt` 1000 keys to 729, the four control files the
same keys with 0, 11, 14 and 15 more laws trivial.

Run `2026-12-06-m1-key-gates` (counts only, salts 1-3, two arms at a time, `scripts/gate/streams_ab.sh` through
`docs/runs/2026-12-06/scripts/m1gates.sh`; A is main's exe at 43317e8, B the new key):

| gate | rules | M | held-out M | `held_lt` M | walk | match | op |
|---|---|---|---|---|---|---|---|
| A against a copy of A | same in 9 of 9 loops | 343, 343 | 3562, 3562 | 8802, 8802 | equal | 1336.120 M, 1336.114 M | 521.1962 M, 521.1962 M |
| A against B | same in 0 of 9 | 343, 340 | 3562, 3568 (+0.2%) | 8802, 8802 | 193.76 M, 193.08 M (-0.4%) | 1336.1 M, 1355.9 M (+1.5%) | 521.2 M, 529.8 M (+1.6%) |

- **Neutral on the default mine.** The rules differ in every loop, as they must (the extras filter drops different
  laws), and M, held-out M and the work counts move by under 2%; by salt the held-out M is -6, +19 and -7. `held_lt`
  M is the table's alone with `lt` off the top, so it does not move.
- **`held_lt.txt` was not regenerated with the key.** Under the new key the generator of that day
  (`held_lt::regenerate_held_lt`, run `2026-12-06-m1-held-lt-regen`, peak commit 13.0 GB) kept 818 laws of size 11 in
  three salts where it kept 1229, so its rule (the smallest size with 1000 laws when a salt ends) picked size 13: a
  file with no law in common with the old one and a larger band. The old file, with 268 laws redundant under the new
  key, stayed until the next section's redraw.

### `held_lt.txt` redrawn at a fixed size 11 from four salts (o1, 2026-12-06)

Decision o1: the band is a constant (`held_lt.rs#HELD_LT_BAND`, 11) and the generator draws salts until it has 1000
laws of that size, so a change of the key moves the number of salts and not the band. Laws of other sizes are now
skipped before any test, because every term a test builds stays interned: peak commit fell from 18.4 GB (the first
try, killed at the cap in its fourth salt) to 6.3 GB, and a kept law is checked for a shared key against kept laws
of the band only, so three salts keep 947 where the old loop kept 818. Run `2026-12-06-o1-held-lt-regen2`: 488, 756,
947 and 1113 kept after salts 1 to 4; the file is the first 1000. 287 of its 1000 lines differ from the old file's.

Counted gates (run `2026-12-06-o1-held-lt-gates`, salts 1-3, two arms at a time; the exes differ in the baked
file, which feeds the extras filter, and both arms are scored on the tree's new file):

| gate | rules | M | held-out M | walk | match | op |
|---|---|---|---|---|---|---|
| old file against a copy | same in 9 of 9 loops | 340, 340 | 3568, 3568 | equal | 1355.9021 M, 1355.9014 M | 529.7802 M, 529.7803 M |
| old file against new | same in 4 of 9 | 340, 341 | 3568, 3573 | 193.08 M, 191.32 M (-0.9%) | 1355.9 M, 1366.5 M (+0.8%) | 529.8 M, 534.1 M (+0.8%) |

- The rules move because the extras filter drops the twins of held-out laws (`driver/extras.rs#scope_extras`), so a
  new held file changes what five of the nine loops are served. Over the three salts M and the control's held-out M
  move by under 0.3% (by salt the held-out M is +28, -23 and 0).
- **The new `held_lt` baseline with `lt` off the top is 968 of 1000 a loop** (8712 over the nine loops; the old file
  read 978 and 8802). It is the same in every loop and arm: the 32 laws fall to the table and the fixed rules.
- `lt` on top on the new file: the next section.

### `lt` on top recounted on the redrawn `held_lt.txt`: 31.8% and 89.8% (s1, 2026-12-06)

f6's cuts (above) were on the old file and the old key. Run `2026-12-06-s1-ltrecount`, the same script and arms as f6
(A, U `LT_ON_TOP=1`, B with `LT_EXTRAS_N=728`; salts 1-3, counts only, one arm at a time on 4 CPUs, total load 68% at
the start), one exe from `crates/` as of `5ba0b498`; 0 of 6 arms failed in each gate, peak commit 5658 MB. Numbers by
salt: `docs/runs/2026-12-06/ltrecount-newfile-summary.txt`. Ratios are against A.

| arm | `held_lt` M | control held-out M | walk | match | op | job cpu | rules (9 loops), naming `lt` |
|---|---|---|---|---|---|---|---|
| A | 8712 | 3573 | 0.19 G | 1.37 G | 0.53 G | 833 s | 1352, 0 |
| U | 5945 (-31.8%) | 3563 (-0.3%) | 0.37 G (1.92x) | 2.10 G (1.54x) | 0.79 G (1.48x) | 1258 s (1.51x) | 1641, 309 |
| B | 890 (-89.8%) | 3495 (-2.2%) | 5.78 G (30.2x) | 31.87 G (23.3x) | 8.99 G (16.8x) | 11120 s (13.3x) | 3704, 2193 |

| | f6 (old file, old key) | s1 (new file, m1's key) |
|---|---|---|
| U `held_lt` cut | -27.7% (by salt -21.4, -28.9, -32.7) | -31.8% (-20.3, -36.7, -38.3) |
| U control | -1.7%, better on 3 of 3 | -0.3% (+0.9, +0.3, -2.0) |
| U matches | 1.54x | 1.54x |
| B `held_lt` cut | -90.6% (824 left) | -89.8% (890 left; -90.5, -90.2, -88.6) |
| B control | -4.0%, better on 3 of 3 | -2.2%, better on 3 of 3 (-1.0, -0.5, -5.0) |
| B matches / walk / op | 22.5x / 28.5x / 16.1x | 23.3x / 30.2x / 16.8x |

- **The verdict stands on the new file.** The defaults cut the band about a third for 1.54x matches and the 728
  extras cut it about 90% for 23x; B's cost reads 30.2x walk and 23.3x matches against f6's 28.5x and 22.5x (the A arms counted
  1.34 G and 1.37 G matches). U's larger cut is within the spread between salts (20% to 38%), so it is not read as a gain of
  the redraw.
- **The control gain did not repeat for U.** f6 read the control better on 3 of 3 salts with `lt` on top at the
  defaults; here it is worse on two salts by under 1% and -0.3% in all, so the defaults are neutral on the control. B
  is still better on 3 of 3.
- Job CPU (1.51x, 13.3x) was taken under other sessions' load and is not a time; the timed A/B (n3) ran on 2026-12-10 (the f4 and h3 bullets of the b3 section, last in this file).

### A ninth operator in the class table is table reach, at a 17th of size 11's classes (p1, r1, t1, 2026-12-06)

Three counts for `docs/superpowers/specs/2026-12-06-operator-rows-design.md`, all on throwaway patches (never
merged) that add an `xnor` row by hand and put it in `classes.rs#OPS`. Nothing was mined and no kernel proof ran.

**p1, the table's cost** (runs `2026-12-06-p1-key8`, `-key9`, `-build8`, `-build9`, `-compare`, release, one run
each at 32 to 95% load; patch `docs/superpowers/spikes/2026-12-06-nine-op-table-count.patch`):

| | eight | nine |
|---|---|---|
| Key learning: rounds, time, peak memory | 26, 62 s, 2.2 GB | 19, 36 s, 1.9 GB |
| Key inputs | 432 | 404 |
| Classes (of them `lt`) | 341,866 (95,616) | 459,217 (119,761) |
| Candidates enumerated | 989,530 | 1,463,513 |
| Build time, peak memory of the build's process | 1.0 s, 0.4 GB | 1.8 s, 0.5 GB |

- 117,412 nine-operator classes are functions the eight-operator table lacks (their eight-operator spelling is over
  size 9; by representative size 39 of 7, 117,052 of 9, 321 of 11). Every eight-operator class is found in the nine
  table, in 341,805 classes: the keys are exact only up to their sampled refuters (a round passes at 0 refuted of
  about 20,000 merges), so the nine key merges at least 90 classes the eight key separates (61 net and the 29 it
  splits the other way; of 33 sampled pairs across those splits 29 were refuted and 4 not).
- Of the 341,805 shared representatives 53,749 (16%) hold an `xnor`, 3,962 (1.2%) are shorter (two nodes each) and
  23 are larger: most of the change is a respelling at equal size. Why an equal-size spelling with `xnor` wins a tie
  was not traced.
- `lookup` of `xor(xor(x, y), -1)` and of `xnor(x, y)` both give `xnor(x, y)`; the eight table gives
  `xor(x, xor(y, -1))`.

**r1 and t1, the table alone on the frozen held-out laws.** Each of the 5000 laws normalized by the table alone
(`classes.rs#Classes::normalize` at width 4 and 3 variables: bottom-up, a node replaced by its representative when
the replacement has a verdict; no library rule, no mined rule), under three tables: eight operators at `SIZE` 9
(today), nine at 9, and the control, eight at 11 on the size-9 key (as `PARKED.md`, "A class table to size 11 (s3,
u1)"). Runs `2026-12-06-r1-transfer4` (the first two) and `2026-12-06-t1-transfer-s11-key9` (all three, peak commit
4.9 GB; it reproduces r1); patches `docs/superpowers/spikes/2026-12-06-table-only-transfer-count.patch` and
`docs/superpowers/spikes/2026-12-06-size11-control-count.patch`.

| | eight at 9 | nine at 9 | eight at 11 |
|---|---|---|---|
| Classes, build time (this run; p1's are above) | 341,866, 1.4 s | 459,217, 1.8 s | 7,963,275, 57.5 s |
| Closed, held_11 / 13 / 15 / 17 (of 1000 each) | 0 / 0 / 0 / 0 | 201 / 122 / 154 / 103 | 930 / 660 / 674 / 566 |
| Closed, the four control files (of 4000) | 0 | 580 (14.5%) | 2830 (70.8%) |
| Closed, `held_lt` (of 1000) | 0 | 0 | 0 |
| Laws with both roots in the table (of 5000) | 750 | 1302 | 3417 |
| Laws with a shorter normal form than today's | | 749 | 1098 (3 larger) |
| Summed normal-form size | 112,492 | 109,204 | 109,212 |
| Closed without the verdict (`Classes::canonical`) | 442 | 1025 | 3348 |

- **`xnor`'s closures are the table's reach, not the name.** 561 of its 580 also close under eight operators at
  size 11, 19 do not. They close because a side's whole function enters the table once `xnor` holds the `-1`: most
  of the printed examples are a `not` placed differently on the two sides (`xor(xor(-1, y), T) = xor(y, xor(-1, T))`,
  both `xnor(y, T)`).
- **It is a cheap slice of that reach.** `xnor` adds 117,351 classes for 580 closures; size 11 adds 7.6 M for 2830
  (4.9 against 0.37 closures per thousand classes added), and builds in 1.8 s against 57.5 s. Inferred from these
  counts only: served in the loops, size 11 lowered held-out M 71% at 1.8x job CPU and 7.8 GB a process (the
  parked entry), and the nine-operator table has not been served at all.
- Neither table closes a law of `held_lt` (nine shortens 5 of its normal forms). Replacements without a verdict
  are over `lt` or `shr1` (all 1482 `CLASS_UNUSABLE` lines of r1's run, both tables, hold one), so the rewriter does
  not take the closures `canonical` counts.
- `SIZE` 10 is the same table as 9: an operator node is 1 plus its two operands and a leaf is 1, so every size is
  odd (run `2026-12-06-t1-transfer-s10-r2`: 341,866 classes, every count equal). A key learned at size 11 had not
  converged at round 41 and died at the 12 GB cap (run `2026-12-06-t1-key8-s11`, 7,974,463 classes), as b1 found
  at 30 rounds.
- Checked in the runs: every normal form agrees with its side exhaustively at width 4; every law holds at widths 4
  to 6 (10 of the 5000 fail `is_law` below width 4 only, over `shr1(-1, 0)` or `shl1(-1, 0)`).
- Not run: the kernel proof of an `xnor` replacement (`rewrite/plan.rs#witnessed` has no arm for it), the miner, and
  the width the gate normalizes at.

### A ninth operator before stage 2: the demand ceiling does not rule `xnor` out, and the nine-operator table alone moves M by 46% (d1, 2026-12-07)

Two counts on the eight-operator rules of run `2026-12-07-rows1-gate-ab` (arm A, 9 loops, the four control bands),
before any of stage 2 of `docs/superpowers/specs/2026-12-06-operator-rows-design.md` is built. The held-out check
was rerun with its per-law lines kept (`docs/runs/2026-12-07/scripts/xnor_demand.sh`, counted by `xnor_demand.py`
beside it); the eight-operator rerun gives the gate's M again (3573; 1263, 1117, 1193 by salt).

| | Eight-operator table (run `2026-12-07-d1-xnor-demand`) | Nine-operator table, same rules (run `2026-12-07-d1-nine-table-held`) |
|---|---|---|
| M under the loops' rules (36,000 law scorings) | 3573 | 5208 |
| of them holding an `xnor`, strict (V) | 102 | 192 |
| of them holding an `xnor`, generous (G) | 418 | 812 |
| M under the table alone (4000 laws) | 1093 (run `2026-12-07-f3-table-eight`, see the next section) | 1133 |
| of them V, G | not counted | 26, 113 |

V is the spec's demand definition (a subterm of exactly two variables equal in value to their `xnor` at width 4; it
gives the spec's 52, 87, 93, 91 per band again). G is a ceiling: a subterm equal in value to `xnor(A, B)` for two of
its own proper subterms, neither constant (182, 174, 216, 221 per band).

- **Count 1 does not end the question.** The spec's pass needs about 107 scorings (3% of 3573). V is 102, just
  under; G is 418, so the name would have to close about a quarter of the laws that hold an `xnor` in any form.
- **Count 2: the table is not a neutral change.** Rules mined under eight operators score 46% worse under the
  nine-operator table (5208 against 3573), and only 394 of the 1635 added scorings hold an `xnor` by G, so the
  loss is not confined to laws about the new operator. The cause is the table's respelled representatives, traced
  in the next section.
- **The table alone is slightly worse on M** (1133 against 1093: 189, 280, 306, 358 by band against 212, 261, 289,
  331), better at size 11 only. So the spec's remark that the nine table "lowers its own table-alone M" has the
  wrong sign on the whole files, and the 580 laws it closes by normal form are not an M gain.
- So a nine-operator arm must mine all its rules again in the new spelling, and a difference between the arms'
  mining drops measures that re-mining as much as the name. The arm with the nine-operator table and the row
  withheld from the miner (the spec's section "Decision 1 re-read after stage 1") is needed to read anything.
- The exe: `docs/superpowers/spikes/2026-12-07-nine-row-held-count.patch` on e3617a7a (the row with `xor`'s `prec`,
  `OPS`, the zip list; six lines), its key regenerated (404 inputs, run `2026-12-07-d1-nine-key`), no stream, pool
  or held-file change. Not checked: that every site treats the row correctly beyond compiling and the 40 checks
  finishing with no panic; the kernel proof of a replacement (`CHECK_FAST` builds none).

### The 46% is respelling: with eight-operator spellings kept, the nine-operator table lowers M by 2.8% (f3, 2026-12-07)

One exe with the ninth row and the nine-operator key, its table built three ways (`F3_TABLE`;
`docs/superpowers/spikes/2026-12-07-nine-row-table-modes.patch` on 8578eccf, key regenerated, run
`2026-12-07-f3-nine-build`), on the same rules, laws and script as the section above:

| Table | M, loops' rules | by salt | M, table alone | laws closed by the join (36 checks) | run |
|---|---|---|---|---|---|
| eight: built without `xnor` | 3573 | 1263, 1117, 1193 | 1093 | 7206 | `2026-12-07-f3-table-eight` |
| hybrid: nine-operator classes, eight-operator spellings | 3474 | 1232, 1080, 1162 | 1014 | 6332 | `2026-12-07-f3-table-hybrid` |
| nine: as the section above | 5208 | 1761, 1659, 1788 | 1133 | 5029 | `2026-12-07-f3-table-nine` |

The hybrid builds both tables and gives every class the eight-operator table has (341,802) that table's
representative; the 117,415 classes only the nine-operator table has keep theirs (each holds an `xnor`), rewritten
over the hybrid's representatives.

- **The row's presence alone moves nothing.** The exe with the row, the nine-operator key and the table built
  without `xnor` leaves the same laws unclosed as the eight-operator exe in each of the 36 checks. That holds while
  no served term has an `xnor`; the sites that act on a term holding one (the truth-table collapse, the provers of a
  replacement, the join's moves) run only in the other two modes and are not separated from the spelling. `prec`
  cannot matter here: its one reader, `rewrite/rules.rs#tie_greater`, compares the heads of a rule's sides, and no
  rule of the 9 sets has an `xnor`.
- **The shared classes' `xnor` spellings account for the whole rise, and more.** The nine-operator table spells
  53,746 of the shared classes differently (15.7%, every one with an `xnor`; 3962 of them smaller). With the
  eight-operator spellings back, M goes from 5208 to 3474: 1734 scorings against the 1635 the nine table added (8
  of the 1635 are laws not proved at all, 36 against 28). Not separated: whether the harm is a different spelling
  as such, or a spelling in an operator no rule mentions. Every respelled representative holds an `xnor`, and no
  arm here respells with the eight operators only; the next section does.
- **Where it shows (the mechanism is inferred, no run shows what the join sees).**
  `rewrite/rewriter.rs#rewrite_uncached` rewrites children first and stops at a node whose class the table stores
  (as its own representative, or through a step with a proof), so the rules and the join meet the table's spellings
  below any node it does not store. Under the nine table the laws closed with no machine proof fall by 1635: those
  the join closes fall by 2177 (7206 to 5029) and those closed without it rise by 542 (25,131 to 25,673). The count
  of distinct replacements with no proof barely moves (`CLASS_UNUSABLE` lines, 8961 eight, 9255 hybrid, 9185 nine),
  though that counts replacements, not laws.
- **Which laws.** The nine table leaves 1862 scorings unclosed that the eight table closes, and closes 227 the
  eight table leaves (net 1635); they are 341 distinct laws, 80 of them lost in all 9 loops. Share of the 1862
  holding each operator, against the share among the eight table's 3573 unclosed: `xor` 48% against 24%, `and` 7%
  against 43%, `or` 10% against 46%, `sub` 83% against 75%, `add` 35% against 28%, `shl1` 35% against 29%, `shr1`
  32% against 25%. So the loss leans to `xor` and away from `and` and `or`.
- **The extra classes alone help a little, net.** With old spellings kept, the 117,415 new classes take M from 3573
  to 3474 (2.8%) under rules that never saw an `xnor`: 210 scorings closed that the eight table leaves, 111 left
  that it closes. The table-alone M goes from 1093 to 1014 (7.2%: 173, 251, 272, 318 by band). The spec's pass is
  3% (107). This is table reach, of the kind the p1 section above measured, and not the vocabulary test, which
  needs rules mined with the name.
- **A count that does not discriminate:** a rule's sides that `Classes::canonical` changes read 77 to 100 left
  sides per rule set (of 124 to 175) under the eight-operator table already; the nine table adds 10 to 29 per set
  and the hybrid 1 to 10, with a lower M. Rule sides that stop matching are not shown to be the mechanism.
- **Not checked:** kernel proofs (`CHECK_FAST` builds none, and `rewrite/plan.rs#witnessed` has no arm for `xnor`),
  so both the nine table's loss and the hybrid's gain count replacements a verdict accepts, not ones the kernel
  proved; the hybrid's representatives as a normal form (argued from the build's order, not asserted in a run);
  the table-alone M of the eight-operator exe under its own key (the 1093 is the table built without `xnor` under
  the nine-operator key, which has 64 fewer `lt` classes, 341,802 against 341,866; the 36 loop checks agree law by
  law). The patch leaves the key out: regenerate it as run `2026-12-07-f3-nine-build` does.
- **What it suggests for a ninth row in the table (a design not built or tested):** enumeration order decides the
  spelling of every class a new operator reaches (`xnor(x, 0)` is met before `xor(x, -1)`), and here that costs far
  more than the operator's classes give. A table that keeps a stored spelling when a row is added (an older row's
  member displaces a newer row's, as `Machine::parse` members displace others now) would be the hybrid by
  construction.

### Respelled with the eight operators only: what the spelling is costs more than how many classes change (h3, 2026-12-08)

The eight-operator table built in four other enumeration orders (`H3_TABLE`;
`docs/superpowers/spikes/2026-12-08-table-order-respelling.patch` on f001fb68, the tree's key), on the rules, laws
and script of the two sections above. Every order gives the same 341,866 classes; only representatives differ.
Base, rev and swap ran on the exe of run `2026-12-07-h3-rev-build` (the patch without flip, bit and the add-free
counts), flip and bit on that of `2026-12-08-h3-rev-build2` (the patch); the add-free counts of all four are in run
`2026-12-08-h3-addfree`, from the second exe.

| Order | classes respelled | add-free to not | not to add-free | M, loops' rules | M, table alone | run |
|---|---|---|---|---|---|---|
| base | 0 | 0 | 0 | 3573 | 1093 | `2026-12-07-h3-table-base` |
| bit: `xor`, `or`, `and` in place of `and`, `or`, `xor` | 2726 (0.8%) | 0 | 3 | 3594 (+0.6%) | 1094 | `2026-12-08-h3-table-bit` |
| flip: larger left operand first | 302,011 (88.3%) | 445 | 113 | 4091 (+14.5%) | 1072 (-1.9%) | `2026-12-08-h3-table-flip` |
| rev: the operators reversed | 26,525 (7.8%) | 1459 | 18 | 5045 (+41.2%) | 1261 (+15.4%) | `2026-12-07-h3-table-rev` |
| swap: `sub` before `xor` | 23,509 (6.9%) | 1715 | 0 | 5230 (+46.4%) | 1286 (+17.7%) | `2026-12-08-h3-table-swap` |

"Add-free" is `Term::add_free` of a class's representative (gates and shifts only). Sizes change only under flip
(150 smaller, 714 larger).

- **The share of classes respelled does not predict the loss.** Flip respells 88% of the classes and costs 14.5%;
  rev and swap respell 7 to 8% and cost 41 to 46%.
- **Rev and swap share one respelling, and it needs no mined rule.** Both put `sub` before `xor` (rev also puts
  `add` last and `lt` and the shifts first). The build meets `(-1, a)` before `(a, -1)` for a compound `a`, so its
  complement is stored as `sub(-1, a)`, not `xor(-1, a)` (a leaf's stays `xor(x, -1)`): swap's 40 outputs have 502
  distinct `CLASS_UNUSABLE` lines holding `sub(-1,` that base's lack, and base's 410 holding `xor(-1,` that swap's lack.
  1459 and 1715 add-free classes get an arithmetic spelling. The rise is the same size per check with and without
  rules: 42 laws a check under the table alone against 41 under the rules for rev, 48 against 46 for swap. Of the
  scorings lost under the rules, 82% and 83% are laws the table alone also loses (1298 of 1581, 1478 of 1782). 95%
  of the lost scorings hold `xor`, 3% `add`, 6 to 7% `sub`. Inferred from the code, not traced per law:
  `rewrite/rewriter.rs#abstract_atoms` makes an `add`, `sub`, `lt` or shift subterm an opaque atom of the
  truth-table prover and the collapse, so a stored `sub(-1, a)` no longer meets a law's `xor(-1, a)`; the sites
  that ask for an add-free term (`rewrite/join.rs#prove_eq`'s per-position check, the collapse of shift terms)
  are a second suspect.
- **Flip costs the mined rules mainly, not the table.** Its table-alone M does not rise (1072), and 588 of its 869
  lost scorings are laws the base table alone leaves open, which the rules closed. It also closes 351 scorings the
  base order leaves, and the laws change with the rule set (7 of 296 distinct ones lost in all 9 loops; rev: 140
  of 249), which is what rules selected under the base spelling and served under another would show. Not excluded
  as contributors: its 445 classes turned arithmetic, its 864 changed sizes, and replacements with no proof
  (`CLASS_UNUSABLE` lines 12,187 against 8961).
- **Bit** changes almost nothing: 2726 classes; 45 scorings lost and 24 closed.
- **Read against the nine-operator table** (f3, above): its 53,746 `xnor` spellings cost 46% under the rules and
  4% under the table alone. Swap costs as much under the rules with no new operator, so these runs do not show
  that an operator the rules never saw is what hurts there. What differs is the profile: the nine table's
  table-alone M barely moves where swap's rises 18%, and its lost scorings hold `xor` at 48% where swap's hold it
  at 95%. Counted since (k3, run `2026-12-08-k3-nine-addfree`,
  `docs/superpowers/spikes/2026-12-08-nine-row-addfree-count.patch`, key from run `2026-12-08-k3-nine-build`): of
  the 53,746 respelled classes 438 go from add-free to not and 151 the other way, 2567 are add-free in both
  spellings and 50,590 in neither. So 94% of the nine table's respellings are arithmetic terms that now hold an
  `xnor` inside, and the classes it turns arithmetic are as many as flip's (445), a quarter of swap's (1715): the
  ninth row's loss is not swap's mechanism in the main.
- **The base order is not neutral.** Exchanging `xor` and `sub` costs 46% under the loops' rules (mined under the
  base order) and 18% under the table alone. `classes.rs#OPS` is documented as the enumeration order and the key's
  header names it, with nothing on its effect on spelling; no record shows the order was chosen for it.
- **Not checked:** kernel proofs (`CHECK_FAST`); rules mined under each order (every arm serves rules mined under the
  base order, so no table is measured with its own rules). Counts per law:
  `docs/runs/2026-12-08/scripts/respell_diff.py`.

### A table spelled by a declared order and built in stages is the same under every enumeration order, and scores M 11% lower (j2 survey, l1 spike, 2026-12-08)

**The survey (j2).** The first proposal was a preference applied where two members of a class meet (a member with
no arithmetic over one with, an older row's member over a newer row's), as `Machine::parse` members displace others
now. Read against `classes.rs#Classes::build` it cannot work:

- The build makes candidates only over each class's first-found term, so the parents of a spelling that lost are
  never candidates: once `xnor(x, 0)` is met before `xor(x, -1)`, nothing over `xor(x, -1)` is built, and a
  preference at the merge has nothing to prefer.
- A second preference breaks the one pass that puts a successor inside the stored representatives (`subst`): a
  class can be displaced twice, and the pass maps a first-found spelling to the middle one without following it
  to the last. Constructed from the code, not seen in a build.
- What is order-proof: the representative is the least member under a declared total order whose first component
  is size, with each size's list final before the next size is built; by induction the candidates of a size then
  do not depend on the order of enumeration. An order that is monotone under replacing a subterm keeps the least
  member's subterms least, so enumerating from representatives loses nothing. A preference that is not size-first
  (bitwise before arithmetic, an old row before a new one) is not monotone and needs the table built in stages.
- The seam between `sub(-1, t)` and `xor(t, -1)` was measured before: `docs/tier-cycle/`, "What the floor is made
  of" (the s1 survey's item on the two spellings of not).
- What a respelling of the table invalidates: the key's sampled merges, the five held-out files, the streams'
  seeds, `the_full_table_is_pinned` and every recorded held-out M. The held files' header did not name the
  spellings (it does from m2, 2026-12-08: `classes.rs#held_header`).
- Prior art (primary sources read by the survey): QuickSpec 2 removes the same order dependence with a declared
  total term order, size first, and prunes with a Knuth-Bendix order (its JFP paper, section 3.2). cvc5 eliminates
  `xnor` and `sub` into a core vocabulary, the opposite of keeping a new operator as a representative. egg and
  egglog break extraction ties by insertion order. babble keeps every spelling in an e-graph and extracts by
  cost. Ruler enumerates from one representative per class, as here, and reports no test of order dependence.
  Nothing was found on a normal form's stability when the signature grows; that a symbol added at the top of a
  precedence leaves the order on old terms unchanged is the survey's argument, not a cited theorem.

**The spike (l1).** `docs/superpowers/spikes/2026-12-08-staged-least-member-table.patch` on 2c47661d (run
`2026-12-08-l1-stage-build`), the tree's key, two builds beside the first-found one:

- *flat*: the least member under (size, the head's precedence, the operands left to right), precedence `add`,
  `and`, `or`, `xor`, `sub`, `shl1`, `shr1`, `lt`, leaves x, y, z, 0, -1. This is the size-first shape of QuickSpec.
- *staged*: the flat build run four times over growing operator sets (`and`, `or`, `xor`, `shl1`; then `add`,
  `sub`; then `shr1`; then `lt`). A class's representative is its least member in the first stage that reaches
  it, with that member's operands replaced by their own representatives. No displacement and no `subst` pass:
  for a word class the stage order does what `Machine::parse`'s preference does (a class reached without `shr1`
  is spelled without it). For an `lt` class this stage list does not, and `lt` before `shr1` does (o2, below).

| Table | fingerprint under base, swap, rev, flip orders | classes respelled | add-free to not, and back | M, loops' rules | M, table alone | run |
|---|---|---|---|---|---|---|
| first-found (today's) | differs by order (the section above) | 0 | 0, 0 | 3573 | 1093 | `2026-12-07-h3-table-base` |
| flat | one (`b08cf979...`) | 43,047 (12.6%) | 983, 190 | 3943 (+10.4%) | 1151 (+5.3%) | `2026-12-08-l1-table-flat` |
| staged | one (`0ccc11c8...`) | 74,710 (21.9%) | 24, 6470 | 3180 (-11.0%) | 876 (-19.9%) | `2026-12-08-l1-table-staged` |

The fingerprints and the counts are in run `2026-12-08-l1-fingerprints`; the stages reach 6316, 166,207, 246,250
and 341,866 classes.

- **Both builds are order-proof:** one fingerprint each under the four enumeration orders of the section above.
- **Staged lowers M under rules mined for other spellings.** M falls 11% under the rules (1125, 987, 1068 by salt;
  309, 856, 903, 1112 by band) and 20% under the table alone (186, 215, 235, 240 by band); the flip order above
  lost 14.5% from the same mismatch of rules and spellings. Laws not proved at all fall from 28 to 17.
  `CLASS_UNUSABLE` lines over the 36 checks go from 8961 to 6783 (2237 to 1705 distinct by text; flat 3412), though
  each table's lines are about its own representatives.
- **The gain is in the laws with no `add` or `sub`.** Under the rules they go from 361 unclosed to 7 (354 of the
  net 393); the laws that hold `add` or `sub` go from 3212 to 3173 (332 closed, 293 lost). Under the table alone:
  141 to 5, and 952 to 871. In all, staged closes 686 scorings the first-found table leaves and loses 293; flat
  closes 268 and loses 638, 332 of them laws with no `add` or `sub`. This is the seam of the h3 section above
  from the other side: 6470 classes go from an arithmetic spelling to an add-free one, where swap sent 1715 the
  other way. So the spike shows what the bitwise stage buys; the declared order under it is shown order-proof,
  not shown better, and with rules mined for the old spellings the arithmetic laws move 1%.
- **A bias the other way, not sized:** the held-out laws are those the first-found table leaves open
  (`streams.rs`' filter on `Classes::normalize`), so any other table starts ahead on them. Flat and the four
  orders of the h3 section also start ahead and score worse, so the filter alone does not make a drop; held-out
  laws drawn under the staged table would size it.
- **Flat is worse than first-found.** Size first, it turns 983 add-free classes arithmetic; M rises 10% under the
  rules and 5% under the table alone, with 53 laws not proved and 12,191 replacements with no proof.
- **The cost in spelling:** the staged table makes 8299 representatives larger than the first-found ones and 8856
  pass size 9 (96 are smaller). Inferred, not counted apart: a bitwise spelling kept though a shorter arithmetic
  one exists, and operands replaced by larger representatives. What larger representatives cost a proof is open.
- **Not checked:** kernel proofs (`CHECK_FAST`); rules mined under the staged table and held-out laws drawn from
  it (the gate with both is what a landing needs); the declared precedence and the stage list, each tried in one
  form only (o2 below adds one stage list), with no arm that keeps the stages and drops the bitwise one; the
  first-found table's fingerprint under the four orders (its dependence on order
  rests on the h3 section's counts); the staged representatives as a normal form (by construction every operand of a representative is a
  representative; `representatives_are_fixpoints_below_the_root` was not run on it); the build's time beyond
  about 2.0 s against 1.0 s for flat in the spike's own timer.
- **With `lt` staged before `shr1`, the stages keep every representative the machine parses (o2, 2026-12-08).**
  `docs/superpowers/spikes/2026-12-08-staged-table-parse-census.patch` on 2c47661d (the l1 patch, a count per sort
  and a second stage list); run `2026-12-08-o2-parse-census3`, script
  `docs/runs/2026-12-08/scripts/parse_census.sh`. Representatives `Machine::parse` refuses (those holding a `shr1`):

  | Table | word classes (246,250) | `lt` classes (95,616) | parsed in first-found, not here |
  |---|---|---|---|
  | first-found | 79,326 | 25,485 | 0 |
  | flat | 80,115 | 26,425 | 789 word, 940 `lt` |
  | staged, `shr1` then `lt` (the l1 list) | 79,326 | 26,224 | 739 `lt` |
  | staged, `lt` then `shr1` | 79,326 | 25,485 | 0 |

  No table parses a class the first-found one does not. With `lt` third, 69,945 `lt` classes are spelled over
  `shr1`-free operands in that stage and 25,671 in the last (186 of those parse once their operands are replaced
  by their representatives). That list gives one fingerprint under the four enumeration orders, respells 74,469
  classes (8585 larger, 9121 past size 9, none smaller; 24 add-free to not, 6470 back), and scores the same M as
  the l1 list, 3180 under the loops' rules and 876 under the table alone, band by band (run
  `2026-12-08-o2-table-ltfirst`): those four bands' scores do not see the 739 classes. The `lt` held-out file is
  scored in the r3 bullet below.
- **One declared list does as well; a stage per operator does not (n1, 2026-12-08).** With the precedence set to
  the stage order (`and`, `or`, `xor`, `shl1`, `add`, `sub`, `lt`, `shr1`), so that one list declares both
  (`docs/superpowers/spikes/2026-12-08-staged-table-one-list.patch` on 2c47661d; run `2026-12-08-n1-stage-variants`,
  script `docs/runs/2026-12-08/scripts/stage_variants.sh`):

  | Stage list | classes respelled | larger, past size 9 | M, loops' rules | M, table alone | laws not proved | run |
  |---|---|---|---|---|---|---|
  | four stages, the l1 precedence (o2 above) | 74,469 | 8585, 9121 | 3180 | 876 | 17 | `2026-12-08-o2-table-ltfirst` |
  | four stages, one list | 79,022 | 8487, 8999 | 3204 | 796 | 17 | `2026-12-08-n1-table-ltfirst` |
  | a stage per operator, one list | 210,081 | 169,389, 167,902 | 4198 | 881 | 47 | `2026-12-08-n1-table-each` |

  Each gives one fingerprint under the four enumeration orders. The one-list table turns no add-free class
  arithmetic (6602 the other way) and has 6181 `CLASS_UNUSABLE` lines against 6783. It leaves 30 word classes
  unparsed that the first-found table parses (their first-found representatives pass size 9; `lt` classes: none
  lost): for a class first reached with `shr1`, whether the representative parses once its operands are replaced
  depends on which least member the precedence picks, so the stages keep the parse preference by construction
  only for classes reached without `shr1` within size 9. A stage per operator makes half the representatives
  larger and scores worse than the first-found table under the rules. With `lt` put in the stage of `add` and
  `sub` (three stages) the table is the four-stage one, fingerprint for fingerprint under the four orders (run
  `2026-12-08-n1-stage-variants2`): `lt` is never an operand, so it adds no word class to its stage.
- **On the `lt` held-out file the staged tables score 12 to 13% worse under `lt` rules mined for the old
  spellings, and `lt`'s side of `shr1` does not show (r3, 2026-12-08).** `held_lt.txt` under four tables of the
  one-list patch's exe, script `docs/runs/2026-12-08/scripts/held_lt_staged.sh`:

  | Table | M, rules mined without `lt` (9 loops) | M, rules mined with `lt` on top (by salt) | M, table alone |
  |---|---|---|---|
  | first-found | 8712 | 890 (275, 285, 330) | 969 |
  | staged, `shr1` then `lt` (the l1 list) | 8712 | 1001 (292, 362, 347) | 969 |
  | staged, `lt` then `shr1` (o2) | 8712 | 1001 (292, 362, 347) | 969 |
  | one list, three stages (n1) | 8712 | 1007 (294, 364, 349) | 969 |

  Under the rules of run `2026-12-07-rows1-gate-ab` (arm A, no `lt` rules) every table leaves 968 of 1000 a loop
  (run `2026-12-08-r3-held-lt-staged`): the file cannot tell the tables apart without `lt` rules. Under arm B of
  run `2026-12-06-s1-ltrecount` (`LT_ON_TOP=1`, `LT_EXTRAS_N=728`; run `2026-12-08-r3-held-lt-staged-ltrules`)
  the first-found row repeats that gate's 275, 285, 330, and the staged tables are 12.5% and 13.1% above it,
  the two four-stage lists alike salt by salt. So the 739 `lt` classes that `shr1` first leaves unparsed (o2) do
  not show in M here either, and `lt`'s place rests on the parse count alone. The rise is of the size the flip
  order lost to the same mismatch of rules and spellings (14.5%, the h3 section); `lt` rules mined under a staged
  table were not run, and the gate's condition 1 (its `held_lt` term needs `LT_ON_TOP` to carry signal) is where
  they would be.
- **For a ninth row:** a row added as a later stage spells only the classes no earlier stage reaches, which is
  the hybrid of the f3 section above by construction. Not run with nine operators.

### The staged class table under rules mined for it: the gate passes, held-out M 15% lower over both arms' held files (staged gate, 2026-12-08)

The rule (`docs/superpowers/specs/2026-12-08-staged-class-table-design.md`): a class is spelled by its least member
under an order read off `classes.rs#STAGES`, in the first stage of that list that reaches it. Arm A is 2c110299, the
first-found table; arm B is 5c22ae15, the staged table. Both are on the key learned until 30 clean rounds in a row
(`docs/tier-cycle/`, "A key that stops at its first clean sample still merges falsely; learned until 30 clean rounds
in a row it does not, and held-out M is unchanged (2026-12-08)"), so the arms differ in spelling alone. Each arm
mined its own rules at salts 1 to 3 (run `2026-12-08-stg-gate-ab`, scored on B's held files); the same rules were
scored on A's held files from A's tree (run `2026-12-08-stg-cross`; `verdict.txt` there has the arithmetic).

| held files | held-out M, A | held-out M, B | B / A | `held_lt`, A and B |
|---|---|---|---|---|
| B's (drawn from the staged table) | 4336 (1510, 1347, 1479) | 3555 (1191, 1161, 1203) | 0.820 | 8712, 8712 |
| A's (drawn from the first-found table) | 3573 (1263, 1117, 1193) | 3146 (1058, 1036, 1052) | 0.880 | 8712, 8712 |

- **Both conditions hold.** Summed over both trees B is 6701 against 7909 (15.3% lower; with the `held_lt` terms,
  equal by arm as expected without `LT_ON_TOP`, 24125 against 25333). On neither tree is B above 1.05 A. The A/A
  mined the same rules in 9 of 9 loops; no arm failed.
- **B wins on both held sets, by more on its own** (0.820 against 0.880). B's files are the harder set for both
  arms. B by band on its own files, per 1000 held laws a loop: 56.8, 88.3, 110.9, 141.4 against A's 68.2, 105.4,
  137.5, 173.7. Table-alone M on B's files: 815 against 1057.
- **B's loops do about half the work:** walk 103.8 M against 191.3 M, job CPU 640 s against 869 s, the loops' own M
  297 against 341 (116, 91, 90 against 112, 112, 117).
- **The build is 2.8 times slower:** median 6319 ms against 2269 ms over the gate's 9 processes an arm (3724 to
  9141 against 1631 to 4977, a loaded machine); every stage is a full build. Both arms have 341,912 classes.
- **Before the gate:** on B the key check refutes 1 of 588,392 sampled merges on 30 fresh seeds (run
  `2026-12-08-stg-key-check`), no held-out replacement is refuted (4118 of 4432 prove in the kernel, 314 have no
  verdict; run `2026-12-08-stg-held-prove`), the order guard passes and its falsifier fails (runs `2026-12-08-staged-falsify`, `2026-12-08-staged-falsify2`).
  The table's fingerprint is `0x8e9e_698e_fdf5_d712`.
- **A gap in the sample, found by the branch's review and fixed after the gate:** a member that displaced its
  class's first-met member was sampled as itself, so the pair fell out as a self-pair and the displaced member was
  never refuted (about 400 of 20,000 merges a round, against about 25 before). The sample now holds the displaced
  member; with it the key check refutes 1 of 599,252, under its bound of 1 in 100,000 (run
  `2026-12-08-stg-key-check3`). The table is unchanged by this.
- **What got longer:** the constant 1 is `xor(-1, shl1(-1, 0))`, two operators where `sub(0, -1)` was one, so the
  table can grow a term: the souper corpus is left at 44 operators (42 first-found), the hand-written one at 54
  (54).
- **Exes** (sha256): A `3c43043a4b57fa70f6ce89249d2f450ceeb9ff03d9a9f648ba1c6073a4e7b839`, B
  `f734417d5ae665a34a6aad30e7c337fd23bf5812b3f975f2bb3c8a98a0d84557`.
- Held-out M recorded before commit 5c22ae15 is on the first-found table; from 5c22ae15 on (on main once merged),
  on the staged table.
- **Not shown:** a ninth operator as a fourth stage; the build's time on a quiet machine. `lt` rules mined under the
  staged table were run since (the b3 section below).

### `lt` rules mined for the staged table: level on `held_lt`, the control lead kept (b3, 2026-12-09)

The staged gate mined without `LT_ON_TOP`, so its `held_lt` term was a constant, and `lt` rules mined for the
first-found spellings scored 12 to 13% worse on a staged table (r3, above). The gate repeated with `LT_ON_TOP=1` in
every arm's `.exe.env` (the default extras, the U arm of s1; `LT_EXTRAS_N=728` in the c3 bullet below): A the
first-found table on the until-dry key (2c110299), B main (3f5a242f), `m1gates.sh` from B's tree, salts 1 to 3,
counts (run `2026-12-09-b3-lt-gate`), then each arm's rules scored on A's held files from A's tree
(`docs/runs/2026-12-08/scripts/staged_cross.sh`, run `2026-12-09-b3-lt-cross`). The A/A has the rules the same in
9 of 9 loops; 0 arms failed.

| Held files | control M, A and B | `held_lt` M, A and B |
|---|---|---|
| staged (B's tree) | 4312, 3528 | 5885, 5898 |
| first-found (A's tree) | 3563, 3106 | 5945, 5966 |
| both | 7875, 6634 (-15.8%) | 11,830, 11,864 (+0.3%) |

- **`held_lt` is level.** Mined for its own spellings, the staged table's `lt` rules leave 0.2% and 0.4% more than
  the first-found table's on the two files, where rules mined for the other spellings left 12 to 13% more. Against
  no `lt` rules (8712 on either file, both tables) each table's cut is 32%, as s1 read for the first-found one
  (5945 is s1's U arm to the unit, on a file drawn again since).
- **The control lead is as without `lt` on top:** 15.8% over both files (15.3% in the staged gate), B below A on
  each tree. Both of the staged spec's conditions hold with `lt` on top, with or without the `held_lt` term.
- **Rules and work:** the last loop holds 155, 142 and 165 rules in B against 184, 165 and 197 in A, of them 42, 26
  and 31 naming `lt` against 27, 33 and 35. Training M 442 against 474; matches 1.30 G against 2.10 G; job CPU 451 s
  against 534 s.
- **At 728 extras the two tables are within 3% on `held_lt`, and the control lead holds (c3, 2026-12-09).** The
  same gate with `LT_EXTRAS_N=728` beside `LT_ON_TOP=1` in every arm's `.exe.env`: A the first-found table
  (2c110299), B main (02f6dc07), run `2026-12-09-c3-lt728-gate`, cross half `2026-12-09-c3-lt728-cross2`
  (`2026-12-09-c3-lt728-cross` failed on a path with a space before scoring anything). The A/A has the rules the
  same in 9 of 9 loops; 0 arms failed. `held_lt` M, A and B: 847 and 819 on the staged file, 890 and 871 on the
  first-found one, 1737 and 1690 on both (-2.7%; +0.3% at the default extras), with B above A at salt 2 on both
  files and below at salts 1 and 3; against no `lt` rules (8712, b3's count, not recounted here) that is a cut of 89.8% for A on its own file and 90.6% for B on its own. Control M:
  4386 and 3501 on the staged file, 3510 and 2961 on the first-found one, 7896 and 6462 on both (-18.2%), B below A
  at every salt on both files. B's control on the first-found file is 987 at each of the three salts; its bands and
  its rules differ between the salts. Why the three sums are exactly equal is not explained (d3); they are not the
  same laws left over: by band (11, 13,
  15, 17) the three salts read 101, 256, 291, 339; 101, 254, 284, 348; and 98, 250, 290, 349, each band within 10
  across salts, where the same rules on the staged file spread up to 25 a band (278, 254, 253 at band 13) and A's
  totals on this file spread 125. The last loop holds 392, 376 and 379
  rules in B against 406, 409 and 443 in A, of them 264, 239 and 244 naming `lt` against 239, 234 and 250.
  Training M 404 against 435; matches 29.12 G against 31.91 G; job CPU 8334 s against 8670 s, which is 18.5 times (B) and
  16.2 times (A) the default-extras arms above (matches 22.4 and 15.2 times); `peakproc` at most 3618 MB against
  3330 MB. Other load was 70 to 86% of the machine during the arms, so the job CPU is a rough figure; the counts are not.
- **Not shown:** `lt` classes by stage (which of the 95,662 the arithmetic stage spells).
- **Timed at last: `LT_ON_TOP=1 LT_EXTRAS_N=728` takes 20.3 times the job CPU of the default, on one salt (f4,
  2026-12-10).** n3's pair (`docs/runs/2026-12-06/scripts/lttimed.sh 1`: one exe at 520c06ae, the staged table, arm A
  with no settings, so `lt` off, arm B with the two; one arm at a time) ran under the CPU lease for the first time
  (run `2026-12-10-f4-lt-timed`, `run.ps1 -Timed -QuietCpus none`, so only the total load was required quiet: 19.3% at
  the start; on the 10 CPUs of `CFF`; the gate read 12% and 14% of the machine as other load during the arms). Job CPU
  1455 s against 72 s (20.3x) and wall 195 s against 14 s (13.5x); matches 10.18 G against 0.267 G (38.1x), walk
  51.2x, `op` 25.2x; `peakproc` 1826 MB against 1570 MB; `held_lt` 241 against 2904 (-91.7%) and the
  control's held laws 1173 against 1191. One salt and one run an arm, so no spread. The ratios are higher than f6's
  (22.5x matches over salts 1 to 3) because the default arm does less work here (0.267 G matches on this salt, 0.45 G
  a salt there), not because B does more (10.18 G against 10.0 G a salt there).
- **Salts 2 and 3 repeat it: 20.7 times over the three salts (h3, 2026-12-10).** The same pair at 80354d83 (run
  `2026-12-10-h3-lt-timed`, same lease and flags, total load 18.7% at the start; the gate read 18 to 30% of the
  machine as other load during the arms, against 12 and 14% on salt 1). Job CPU 1426 s against 70 s on salt 2 (20.3x)
  and 1518 s against 70 s on salt 3 (21.5x); with salt 1, 4399 s against 212 s (20.7x), by salt 20.3x, 20.3x and
  21.5x. Wall 202 s against 18.5 s and 219 s against 14.5 s. Matches 40.4x and 41.1x (39.8x over the three salts,
  29.12 G against 0.732 G). `held_lt` 312 and 266 against 2904 (819 against 8712 over the three, -90.6%); the
  control's held laws 1180 against 1161 and 1148 against 1203 (3501 against 3555 over the three, -1.5%, worse on
  salt 2). One run an arm a salt.
