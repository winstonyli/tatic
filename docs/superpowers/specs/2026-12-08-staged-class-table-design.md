---
status: done
---

# The class table spelled by one declared operator list, built in stages

## Intent and why

A class's representative in church-bv's class table is its first-found member, so the order of
`crates/church-bv/src/classes.rs#OPS` and of the operand sizes decides how the classes are spelled. No record shows
that order was chosen for its effect, and it is not neutral: another order of the same eight operators, or a ninth
operator, moves held-out M by tens of percent (`docs/tier-cycle/`, "Respelled with the eight operators only: what
the spelling is costs more than how many classes change (h3, 2026-12-08)"). Goal 2 (`ROADMAP.md`, "Goals") grows
the vocabulary, and today every new operator respells the old classes.

This spec replaces "first found" with a rule that does not mention enumeration: a class is spelled by its least
member under an order read off one declared list of operators, in the first stage of that list that reaches it.
The measurements are in `docs/tier-cycle/`, "A table spelled by a declared order and built in stages is the same
under every enumeration order, and scores M 11% lower (j2 survey, l1 spike, 2026-12-08)" (the l1 section below);
nothing here is built. Statements were read in the code or measured there unless marked "inferred".

## Goals, non-goals

- Goal: the table is a function of the key and one declared list; the same table comes out under any enumeration
  order.
- Goal: an operator appended as a new last stage leaves every existing representative as it is, provided the key
  still separates the same classes (a key learned again can only split a false merge).
- Goal: the `Machine::parse` displacement, its `moved` map and its `subst` pass go; the list does their work.
- Goal: held-out M no worse than the first-found table's, each table under rules mined for it (the gate below).
- Non-goals: the ninth row itself (`docs/superpowers/specs/2026-12-06-operator-rows-design.md`, stage 2); the
  `lt` sort (`PARKED.md`, "The class table's `lt` sort, and table steps over a nested `lt`"); finding the best list
  (one is measured).

## The rule

One constant replaces `OPS`:

```rust
/// The operators the table enumerates, in stages; its flattening is the head precedence.
pub const STAGES: [&[usize]; 3] = [&[AND, OR, XOR, SHL1], &[ADD, SUB, LT], &[SHR1]];
```

- **The order on terms**: size; then the head (a leaf below an operator; leaves in the order x, y, z, 0, -1;
  operators by their place in the flattened list); then the operands, left to right. It is total, and replacing a
  subterm by a smaller term makes the term smaller.
- **A stage's least members**: the terms to size 9 over the operators of the stages up to and including it (a
  shift's second operand is 0, `lt` is never an operand, as now), enumerated from that stage's least members only,
  each class keeping its least member. A size's list is final before the next size is built, which is what makes
  the result independent of the order the candidates are met in.
- **A class's representative**: its least member in the first stage that reaches the class, with that member's
  operands replaced by the representatives of their classes. A stage's new classes are taken in increasing order,
  so an operand's representative exists when it is needed. Every operand of a representative is then a
  representative (`representatives_are_fixpoints_below_the_root`, now by construction), and a representative can
  pass size 9 (8999 do; today's `subst` pass already makes some).

What the list encodes:

| Choice | What it buys | Evidence (the l1 section) |
|---|---|---|
| gates and `shl1` first | a class with a bitwise spelling keeps it: 6602 classes go from arithmetic to add-free, none the other way | run `2026-12-08-n1-stage-variants` |
| `lt` with `add` and `sub`, before `shr1` | every `lt` class the first-found table parses is parsed; `shr1` first loses 739 | runs `2026-12-08-o2-parse-census3`, `2026-12-08-n1-stage-variants2` |
| `shr1` last | a word class reached without `shr1` within size 9 is spelled without it, as the displacement did | run `2026-12-08-n1-stage-variants` |

## Approaches

All scored on the same rules (mined for the first-found spellings) and held-out laws; numbers and runs are in the
l1 section. First-found: M 3573 under the loops' rules, 1093 under the table alone.

| Approach | M, rules | M, table alone | Verdict |
|---|---|---|---|
| Stages, one list (this spec) | 3204 | 796 | proposed |
| Stages and a separate precedence (`add` first) | 3180 | 876 | a second declaration for 0.8% under rules that will be mined again |
| A stage per operator | 4198 | 881 | rejected: half the representatives grow; worse than first-found under the rules |
| Flat least member, size first (QuickSpec's shape) | 3943 | 1151 | rejected: turns 983 add-free classes arithmetic |
| A preference where two members merge | not built | | rejected by the j2 survey: the losing spelling's parents are never candidates |

All four built ones are order-proof. The staged build is the novel one: the survey found no system that stages a
least-member table by operator set. The three-stage list is the four-stage one of the runs (`lt` in a stage of its
own after `add` and `sub`): the two give one fingerprint (run `2026-12-08-n1-stage-variants2`).

## End-state fit

- `classes.rs#Classes::build` holds the stage loop over one private least-member builder, which takes the order
  its loops meet the operators in and the direction of the operand sizes as arguments (enumeration only: the head
  precedence is always `STAGES`'); production passes the list's. It returns the table and
  the merge sample. Deleted: the `Machine::parse` test at a merge, `moved`, `subst`, `OPS`, and `BuildStats` (the
  build's time is taken by `Classes::get`, the `lt` count for its `CLASSES` line from the representatives; the pin
  is the class count and the fingerprint).
- The sample `regenerate_key` refutes is (member, its class) from the last stage's enumeration, each resolved to
  the class's representative when the build ends. Inferred to feed the refuter as well as today's: the partition is
  the same, the pairs differ.
- `Key::header` names the operator set in `OP_INFO` order, so regrouping stages never invalidates a key; a
  stage list's identity is in the fingerprint the held files' headers carry. The key's inputs stay and the header
  line is edited. `KEY_CHECK=1` counts the merges `regenerate_key`'s refuter refutes on 30 seeds the learning never
  used and fails above 1 in 100,000 (decisions 4 and 5; a check for zero cannot pass, since a sample differs by
  table).
- Guard: `the_table_is_the_same_under_any_enumeration_order` builds the size-7 table with the operators reversed,
  with `sub` and `xor` exchanged, and with the operand sizes descending, and compares each fingerprint with the
  list's order. No lint can see spelling drift, so the guard is a test.
- One-time regeneration, a rebuild between steps, each by its existing command: the key's header and its check
  round (the held headers carry the key file's hash), the four held files
  (`regenerate_held`), `held_lt.txt` (`held_lt::regenerate_held_lt`), then the pins (`the_full_table_is_pinned`,
  the stream digests in `streams.rs`) and the tests that hold spellings or the old shapes:
  `the_size_5_table_maps_terms_to_their_representatives`, `a_key_with_another_header_names_the_regeneration`, the
  `displaced` and `merges` reads in `regenerate_key` and the pin.
- Docs in the same commits: `classes.rs`'s module doc and `docs/TOUR.md`'s "Class table" state the rule;
  `CLAUDE.md`'s op-site line and `scripts/check/op_site_allowlist.txt` name `STAGES`; the operator-rows spec's
  "`OPS` grows" becomes "a new last stage"; decision 7 of
  `docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md` gets one line pointing here. `PARKED.md`:
  the order-sensitivity entry is deleted; the entries citing decision 7 or `classes::OPS` are re-read; "Cache the
  built class table" gets the measured build time.
- Recorded held-out M stays as written; the landing's section in `docs/tier-cycle/` names the commit after which
  numbers are on the staged table.

## The gate

Arm A is main; arm B is the staged table with its held files and pins. Each arm mines its own rules:
`docs/runs/2026-12-06/scripts/m1gates.sh` from B's tree (an A/A, then A against B, salts 1 to 3; 49 min for run
`2026-12-07-rows1-gate-ab`; needs `tools/runs` built). A held law is one its own table leaves open, so each arm's
set favours the other table: the same rules are therefore scored on A's held files too, from A's tree
(`tools/runs` built there as well), with `scripts/gate/streams_ab.sh --held-only <exe> <the gate run's ab dir>
<arm> 1 2 3` once per arm, each arm's rules under its own exe (no second sweep; a law file's header is not read
by `CHECK_LAWFILE`). Both runs give `held.txt` and `held_lt_total.txt` per arm and salt, which the conditions sum.

Before the gate: the church-bv suite is green on B, the order guard passes, and `held_out_replacements_prove`
passes (kernel proofs; the gate's M is counted with `CHECK_FAST`).

B lands when both hold, "M" being held-out M:

1. Summed over both trees' held files, `held_lt` included, B's M is at most A's.
2. On neither tree's control bands is B's M more than 5% above A's.

Reported with the verdict, for the user to weigh: the build's time (the median of each arm's `CLASSES ... built in`
lines; in the spike's held-out checks, four at a time on a loaded machine, 2.5 to 6.1 s against 1.0 to 2.9 s for
the first-found build in the same processes, with every stage a full build; runs `2026-12-08-l1-table-staged`,
`2026-12-08-o2-table-ltfirst`, `2026-12-08-n1-table-ltfirst`), job CPU, and the table-alone M. A fail is recorded with the cross table and the branch is not merged.

## Decisions (the user's, 2026-12-08)

1. The declaration is one list, not a list and a precedence (p1).
2. The gate's rule: the two conditions, scored on both arms' held sets, with the 5% bound (q1).
3. The gate keeps its `held_lt` term and mines without `LT_ON_TOP`; condition 1 is reported with and without the
   term (s1).
4. The staged table lands on main's key, checked by rate; a key learned again for it to its first clean round was
   no better (y1).
5. The key's stop rule (30 clean rounds in a row) lands first, as its own change with its own gate, so each gate
   measures one thing (z1). Arm A of this spec's gate is therefore the first-found table on that key.

Outcome: the gate passed (`docs/tier-cycle/`, "The staged class table under rules mined for it: the gate passes,
held-out M 15% lower over both arms' held files (staged gate, 2026-12-08)").

## Not verified

- Rules mined under a staged table, held-out laws drawn from one, kernel proofs under one: the gate.
- `held_lt` under rules mined for a staged table. Scored since under old rules (r3, the l1 section): with no
  `lt` rules every table leaves 968 of 1000 a loop, so the gate's `held_lt` term is a constant unless an arm mines
  with `LT_ON_TOP`; with `lt` rules mined for the old spellings the staged tables are 12 to 13% worse, alike
  whichever side of `shr1` the `lt` stage is on, so `lt`'s place rests on the parse counts.
- Each arm's extras are filtered against its own held laws only, so a law of the other arm's set can be among
  them. Not sized; it works in both directions.
- 30 word classes the first-found table parses (through representatives past size 9) are unparsed under the one
  list; the separate precedence loses none. Their cost is inside the gate's M, not counted apart.
- What representatives past size 9 do to the streams seeded from them and to the held bands.
- The build's time once `lt` is a pass over the arithmetic stage's lists and the first stage is small (6316
  classes): two large enumerations then remain. Inferred, not built.
- A ninth operator as a fourth stage (the f3 hybrid is its measured stand-in).
