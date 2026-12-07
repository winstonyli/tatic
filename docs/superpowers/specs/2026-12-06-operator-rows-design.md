---
status: draft
---

# Operator rows: a ninth church-bv operator as one row, and the vocabulary test (goal 2)

## Intent and why

Goal 2 (`ROADMAP.md`, "Goals") rests on a premise nothing has tested: that the vocabulary can grow and that a mine
over the grown vocabulary pays. The only operator added so far, `lt`, was added by hand at about eighteen sites.
Decision h1 (2026-12-06) picks the mechanism: an operator of church-bv is one data row from which its other forms are
derived, so a new operator is one row, checked (its value function against its bit form by a test, its witness by the
kernel). Nothing here is built.

Research and review rounds: workflows `wf_011c2a31-f7a`, `wf_65ff4a02-267`, `wf_d2145621-0c7`, `wf_0f405cbe-ad9`.
Statements were read in the code unless marked "inferred". "What the reviews found" says how the design changed.

## Goals, non-goals, anti-goals

- Goal: a ninth operator enters as one row with no per-site code, and a counted gate says whether mining with it
  lowers held-out M at a stated cost.
- Non-goals: unary operators (an operator node has two operands, and `not(x, 0)` is as
  large as `xor(x, -1)`, so a unary row saves nothing until the term form changes); operators with state (see
  "Parked"); any kernel change; miner-proposed rows.

## The sites

`crates/church-bv/src/rewrite/term.rs#OP_INFO` is already a table of eight rows (`name`, `carries`, `bitwise`,
`shift`, `prec`, `truth`, `words`). Around it the same facts are restated per operator, mostly by numeric literal:

| What | Where | For a ninth id today |
|---|---|---|
| Bit form | `term.rs#Term::bit`; `crates/church-bv/src/machine.rs` (`term_gb`, `BIT_OPS`, `pos_bit`) | panic |
| Church circuit | `term.rs#ops_for` (an `[Expr; 8]`, the type also in `rewrite/plan.rs` and `rewrite/values.rs#refl_law`) | compile error |
| `GoodBv` witness | `rewrite/plan.rs#witnessed`: an in-memory memo keyed by numeric id for and, or, xor; `shared_lemma` for the rest | `unreachable!` |
| Machine step | `machine.rs#Machine::step` (arms 1, 2, 3, 6; any other id is an adder, a subtractor from id 4 up) | silent: run as a subtractor |
| Value form | `rewrite/values.rs#zip_op` (eight hand-listed entries); the test `op_info_words_match_the_wasm_rows` | compile error |
| Commutative, associative | `rewrite/rewriter.rs#rewrite_uncached` (any id outside add, sub, lt and the shifts has its operands swapped); `crates/church-bv/src/search.rs#twin_key` and `crates/church-bv/src/held_lt.rs` (`[ADD, AND, OR, XOR]` by hand); `rewrite/join.rs#join_eqs` (`[AND, OR, XOR]`) | silent: swapped whether or not it commutes; twins not merged, so held-out laws leak into the served set |
| Class table | `crates/church-bv/src/classes.rs#Classes::lookup` matches a term by its values, whatever its operators | silent: see "The class table" |
| Supply | `miner/candidates.rs` (the pool's operators, `0..5` and the top words; the candidate filter, `lt` or add); `crates/church-bv/src/streams.rs` (`stream_sets`, `lt_stream_sets`, `top_words`); `held_lt.rs`; `classes.rs#HELD_FILES`; `LT_ON_TOP`; `scripts/gate/streams_ab.sh` | `lt` only |
| Count | `term.rs`: `assert!(OP_INFO.len() <= 8)` (`rules.rs#CLASSES` and the shape's fold follow the length silently) | compile error |

## The row

A gate (an operator with no state: `and`, `or`, `xor`, and every candidate below) is given by today's fields `name`,
`words`, `prec` and `truth`, with `truth` an option and the `bitwise` flag deleted (a gate is a row that has one). So
the row needs no new field. What changes is that every and/or/xor arm in the table above asks the row:

- bit form, witness and machine step read `truth`, the machine's gate arm ahead of the adder wildcard. The Church
  circuit and its `Gb` witness are today three closed constants in tatic-wasm (`encoding/gates.rs`,
  `encoding/tables.rs#GoodOps`) and `search.rs#Gates` has only `and`, `or`, `xor`: a gate built from `truth` needs one
  builder (a two-level case on the operands' bits with constant branches collapsed, which gives and, or, xor as
  today's `Expr`s) and one `Gates` method, witnessed through `good2` as `witnessed` does today, both in church-bv;
- commutativity and associativity are computed from `words` at width 3, exhaustively, for every row (`add` included),
  and replace the four hand lists;
- the `[Expr; 8]` types, the zip list (a macro over the table) and the shape's root bits follow the table's length;
  a new row's `prec` is distinct from every other row's;
- `words` stays the hot loop, untrusted, tied to `truth` by one generic test at widths 1 to 8.

Ids stay `usize` and a row is appended, so `Node` keeps its 32 bytes, addresses and hashes do not move and
`Machine::key` keeps old lemma-cache entries valid. The shape is a prefilter that admits false matches and never
loses one, so a ninth root bit cannot change rules or M, but the `match` and `walk` work counts can (inferred; the
first gate records the new baseline). `enum Op` is needed by none of this.

## The class table

`Classes::lookup` finds a term's class by its values and the rewriter replaces the term by the class's
representative, with a kernel-checked law. So a new gate that abbreviates an existing term (`xnor(x, y)` for
`xor(xor(x, y), -1)`) is rewritten back to the old spelling before the miner sees it. `lt` escapes only because the
table enumerates it as a sort of its own. Every gate is an abbreviation (of and, or, xor and -1), and the prior is
against them: `PARKED.md`, "Definitions as an enumerator vocabulary (v0.4's definitions lever)", decided against
2026-10-26 because an abbreviation's reach did not transfer. So a null result is the expected one, and is a finding.

- **In the table** (`classes.rs#OPS` grows). Representatives are the smallest term of a class, so `xnor(x, y)` (size
  3) becomes the normal form and normal forms fold to the new name: the one design in which an abbreviation can pay
  on laws that never spell it. But the table's key is learned for its operator list, the five held files carry that
  key's hash in their header and are drawn from streams seeded by representatives, and those seeds are filtered to
  the eight base operators. So the key, the streams and the held files are all regenerated: the test compares two
  worlds, and is like for like only if both serve and score the same frozen law texts. The table's cost with nine
  operators is counted in "Stage 1's count". This is part (b) of
  `PARKED.md`, "Defined operators inside `Term`, and normal forms that fold them", reopened.
- **Kept out** (`lookup` declines a term holding an operator outside `OPS`; `twin_key` and the stream filters
  follow). The row needs its own stream sets and held band, as `lt` has. A node whose class the table holds returns before any
  mined rule is tried, so a rule that introduces the new name fires only on nodes outside the table (four variables,
  or a function the table lacks): transfer to the old bands is limited to those, and two spellings of one value
  coexist, the seam that one spelling of `not` removed for a 7.5% cut (same entry).

## Order of work

"Same" means rules the same in 9 of 9 loops on the counted gate (as run `2026-11-21-ltk-gate-ab2`: minutes with the
arm cache, about an hour cold), with work counts reported.

1. **A count, first and before decision 1**: on a throwaway branch, `OPS` of nine with a hand-added row, the key
   regenerated (rounds, time), then the table's size, build time and memory. It prices "in the table" and is the
   cheapest result that could rule it out.
2. **Gate rows and the cap.** The changes of "The row", with no ninth row. Check: the derived `Expr`s equal the old
   ones for and, or, xor at widths 1 to 8 (one thread: `Expr` is not `Send`); the builder and the two predicates are
   tested with a synthetic gate that neither commutes nor associates; the counted gate: same. Dispatch on a ninth id
   cannot be tested here (a test cannot append to a const table); stage 3's test is the first. Guard, since the
   cleanup removes literals: `scripts/check/op_site_check.sh` (with its `op_site_check_check.sh`) fails when a file
   names an operator, by constant or by numeric literal in an operator match, more often than an allowlist that only
   shrinks, seeded with the stateful operators' arms.
3. **The ninth row**, by the choice above. Both ways the miner's pool and candidate filter read the rows outside the
   base list. In the table: `OPS`, the key, the streams and the held files regenerated, and a way to serve and score
   frozen law files under either table. Kept out: the `lt` supply takes a list of top rows (`lt` and the new row),
   `HELD_FILES` and the gate scripts follow, and held selection is `held_lt.rs#class_test` with `LT` read as the
   row; check: with only `lt` listed, the old and new exe under `LT_ON_TOP=1` are the same. One test drives the
   shipped row through every site of the table above, `lookup` included.
4. **The vocabulary test.**

## Stage 1's count (p1, 2026-12-06)

`OPS` of nine with a hand-added `xnor` row, against eight in the same harness (release, one run each at 32 to 95%
machine load; runs `2026-12-06-p1-key8`, `-key9`, `-build8`, `-build9`, `-compare`; the patch is
`docs/superpowers/spikes/2026-12-06-nine-op-table-count.patch`, never merged):

| | eight | nine |
|---|---|---|
| Key learning: rounds, time, peak memory | 26, 62 s, 2.2 GB | 19, 36 s, 1.9 GB |
| Key inputs | 432 | 404 |
| Classes (of them `lt`) | 341,866 (95,616) | 459,217 (119,761) |
| Candidates enumerated | 989,530 | 1,463,513 |
| Build time, peak memory of the build's process | 1.0 s, 0.4 GB | 1.8 s, 0.5 GB |

- The cost does not rule "in the table" out: the build is under 2 s and half a GB either way.
- `xnor` is not only an abbreviation inside a size-bounded table. 117,412 of the nine-operator classes are functions
  the eight-operator table lacks (their eight-operator spelling is over size 9); all 341,866 old classes remain. So
  the table grows 34%, and with it what `lookup` answers before any mined rule is tried.
- Of the representatives of classes both tables hold, 53,749 (16%) hold an `xnor` but only 3,962 (1.2%) are shorter
  (two nodes each): most of the change of normal forms is a respelling at equal size. Why an equal-size spelling
  with `xnor` wins a tie was not traced.
- `lookup` of `xor(xor(x, y), -1)` and of `xnor(x, y)` both give `xnor(x, y)`, as "The class table" says.
- Each key is exact only up to its sampled refuter (a round passes at 0 refuted of about 20,000 merges): the nine-operator
  key merges at least 90 classes the eight-operator key separates, and the reverse 29.
- Not run: any other test on the nine-operator build; the miner, the streams and the held files (stage 3).

## The table alone on the frozen held-out laws (r1, 2026-12-06)

On the count's patch, each of the 5000 frozen held-out laws normalized by the table alone
(`classes.rs#Classes::normalize` at width 4 and 3 variables: bottom-up, a node replaced by its representative when
the replacement has a verdict; no library rule, no mined rule, no kernel proof run), under each table. Run
`2026-12-06-r1-transfer4`; patch `docs/superpowers/spikes/2026-12-06-table-only-transfer-count.patch`, never merged.

| File | Closed, eight | Closed, nine | Laws with a shorter normal form under nine |
|---|---|---|---|
| held_11 | 0 | 201 | 203 |
| held_13 | 0 | 122 | 167 |
| held_15 | 0 | 154 | 204 |
| held_17 | 0 | 103 | 170 |
| held_lt | 0 | 0 | 5 |
| all | 0 | 580 | 749 |

- **The nine-operator table closes 580 of the 4000 control laws (14.5%) with no rule, and none of `held_lt`.** No law
  closes under eight alone and no normal form grows. Summed normal-form size falls 2.9% (112,492 to 109,204 nodes).
- **How they close:** a side's whole function enters the table (laws with both roots in the table: 750 to 1302 of
  5000), because its shortest spelling drops to size 9 once `xnor` holds the `-1`; the examples are all a `not`
  placed differently on the two sides (`xor(xor(-1, y), T) = xor(y, xor(-1, T))`, both `xnor(y, T)`). So this is the
  table's reach growing, which a larger `SIZE` with eight operators would also give, at a cost not counted here.
- Without the verdict (`Classes::canonical`, which `twin_key` uses) eight closes 442 and nine 1025; the 442 are
  replacements over `lt` or `shr1` that have no proof (all 1482 `CLASS_UNUSABLE` lines hold one), so the rewriter
  does not take them.
- Checked in the run: every normal form agrees with its side exhaustively at width 4; every law holds at widths 4
  to 6 (10 of the 5000 fail `is_law` below width 4 only, over `shr1(-1, 0)` or `shl1(-1, 0)`).
- Not run: the kernel proof of an `xnor` replacement (`rewrite/plan.rs#witnessed` has no arm for it), the miner, and
  the width the gate normalizes at.

## The vocabulary test

The counted gate over salts 1 to 3. `lt` on top already cuts its own band 31.8% with the control at -0.3% for 1.54x
matches (`docs/tier-cycle/`, "`lt` on top recounted on the redrawn `held_lt.txt`: 31.8% and 89.8% (s1, 2026-12-06)"),
so a 20% cut on a row's own laws would only repeat it.

- In the table: M on the frozen law texts of today's four control bands falls beyond the salt-to-salt spread, at a
  stated cost in matches and table size. This is the transfer `lt` never showed.
- Kept out: the row's own band falls at least 25% at no more than 1.54x matches; the control is reported either
  way (a fall there is the transfer sought, a rise over 3% a failure).

The library's hand-named shift rules exist for and, or, xor only, so a ninth gate starts without them.

Demand in the held files (laws of 1000 holding a subterm equal in value to the candidate; width 4, subterms of size
3 to 9, at most two variables; counted by two independent scripts):

| Candidate | held_11 | held_13 | held_15 | held_17 | held_lt | Today's spelling |
|---|---|---|---|---|---|---|
| `xnor` | 52 | 87 | 93 | 91 | 5 | `xor(xor(x, y), -1)`; commutes and associates |
| `andn` | 37 | 56 | 66 | 74 | 0 | `and(x, xor(y, -1))`; does neither |

The bands hold only the eight operators, so the census can only show abbreviations.

## Open decisions (the user's)

1. After stage 1's count: in the table, kept out, or neither (stop, with or without stage 2 as a cleanup).
2. The first row: `xnor` or `andn`.

## End-state fit

- Changed in place: the rows of "The sites", each literal arm for and, or, xor replaced by a read of the row, in
  `crates/church-bv/src/rewrite/term.rs` and the files that table names. New, beside `OP_INFO`: the gate builder, the `Gates` method, the
  two predicates. Deleted: the `<= 8` assert, the `[Expr; 8]` types, the `bitwise` flag, the four commutative lists; with a second top row, `LT_ON_TOP` as a boolean.
- Docs with the commits: `docs/TOUR.md` (the operator table and glossary), `docs/learned-vs-fixed.md` when a row is
  added, `ROADMAP.md` (a milestone line once decision 1 is made), and the `PARKED.md` entries below when this spec
  turns `active`.

## Parked

- Rows for operators with state (add, sub, lt, shl1 as cells: an output and a next-state program over `x`, `y` and a
  state bit, and a `Last` finish for `lt`), which would replace the flags `carries`, `bitwise`, `shift` and
  `witnessed`'s other arms. No candidate needs a cell: parity is one (a `Last` cell, no fixed spelling at
  every width; signed less-than is another) and no held law can ask for one. Trigger: the test passes and the next candidate is not a gate, or the
  user's call as a cleanup. `shr1` reads the next position, which no cell does, and stays written by hand.
- `enum Op` (`PARKED.md`, "Operators as an `enum Op`, with their bit-level and kernel forms in the rows"): narrows
  to the id type alone once stage 2 lands.
- Miner-proposed rows. Trigger: the test passes. Unary rows. Trigger: a one-operand term form.

## What the reviews found

Round 1: an abbreviation is folded away by the class table; a ninth id would run as a subtractor; hand lists leak
twins. Round 2: "in the table" regenerates key, streams and held files; a test cannot append to a const table.
Round 3: the prior against abbreviations; the miner's pool and filter; the gate circuit's home; the count goes
first. Cut: the fields `look`, `top`, `out`, `next`, `finish`, the cells and lists stages, parity, three decisions.

## Not verified

- The time and memory of a new held band (`held_lt`'s regeneration peaks at 6.3 GB since o1).
- What serving and scoring frozen law files under a table they were not drawn from needs beyond a relaxed header.
- That no output order depends on a term's address (only the shape grouping was read).
