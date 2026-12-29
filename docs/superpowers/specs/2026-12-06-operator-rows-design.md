---
status: done
---

# Operator rows: a ninth church-bv operator as one row, and the vocabulary test (goal 2)

## Intent and why

Goal 2 (`ROADMAP.md`, "Goals") rests on a premise nothing has tested: that the vocabulary can grow and that a mine
over the grown vocabulary pays. The only operator added so far, `lt`, was added by hand at about fourteen sites (`PARKED.md`, "Defined operators inside `Term`, and normal forms that
fold them").
Decision h1 (2026-12-06) picks the mechanism: an operator of church-bv is one data row from which its other forms are
derived, so a new operator is one row, checked (its value function against its bit form by a test, its witness by the
kernel). Statements were read in the code unless marked "inferred".

Status 2026-12-29: stage 1 (the gate rows and the cap) is built
(`docs/superpowers/plans/2026-12-07-operator-rows-stage1.md`, "Outcome"); the body is the design as written on
2026-12-06 and re-read after it, so its "not built" wording is as of then. Stage 2 (the ninth row and the vocabulary
test) is not built (`OP_INFO` has eight rows) and is parked, with decisions 1 and 2 of "Open decisions" still open:
see "Parked" below. The spec never went `active`; this front matter overrides "when this spec turns `active`" in the
End-state fit.

## Goals, non-goals

- Goal: the derived forms of a gate (bit form, circuit, witness, machine step, value form, the commutative sort, the
  join laws, the shape) come from its row with no per-site code, and a counted gate says whether mining with a ninth
  row lowers held-out M at a stated cost. What a row is served and scored on (streams, held band, top lists, gate
  scripts) stays per-row work, in stage 2.
- Non-goals: unary operators (an operator node has two operands, and `not(x, 0)` is as large as `xor(x, -1)`);
  operators with state; any tatic-kernel change; miner-proposed rows (see "Parked").

## The sites

`crates/church-bv/src/rewrite/term.rs#OP_INFO` is already a table of eight rows (`name`, `carries`, `bitwise`,
`shift`, `prec`, `truth`, `words`). Around it the same facts are restated per operator, mostly by numeric literal:

| What | Where | For a ninth id today |
|---|---|---|
| Bit form | `term.rs#Term::bit`; `crates/church-bv/src/machine.rs` (`term_gb`, `BIT_OPS`, `pos_bit`) | panic |
| Church circuit | `term.rs#ops_for` (an `[Expr; 8]`, the type also in `rewrite/plan.rs` and `rewrite/values.rs#refl_law`; nothing ties the 8 to the table's length) | panic: `ops[8]` out of bounds in `Term::eval` |
| `GoodBv` witness | `rewrite/plan.rs#witnessed`: an in-memory memo keyed by numeric id for and, or, xor; `shared_lemma` for the rest | `unreachable!` |
| Machine step | `machine.rs#Machine::step` (arms 1, 2, 3, 6; any other id is an adder, a subtractor from id 4 up) | silent: run as a subtractor |
| Value form | `rewrite/values.rs#zip_op` (eight hand-listed entries); the test `op_info_words_match_the_wasm_rows` | compile error |
| Commutative sort | `[ADD, AND, OR, XOR]`, the same line three times: `crates/church-bv/src/search.rs#twin_key` (twice) and `crates/church-bv/src/held_lt.rs` | silent: twins not merged, so held-out laws leak into the served set |
| Gate or not | `rewrite/rewriter.rs#rewrite_uncached`: inside its `o != ADD` branch, any id outside sub, lt and the shifts is collapsed and has its operands swapped; `abstract_atoms` takes any id outside add, sub, lt and the shifts as bitwise; `term.rs#Term::add_free` reads the `bitwise` flag | silent: treated as a commuting gate |
| Join laws | `rewrite/join.rs#join_eqs`: `LawKind::Assoc` and `Comm` for add, `LawKind::Bitwise` for `[AND, OR, XOR]`; `law_eqs` does not check a law | silent: no laws for the row |
| Shape | `term.rs`: bits 0 to 7 the root operator, bits 8 to 60 the (operator, side, child class) triples folded mod 53 (`side_bit`, with `rules.rs#CLASSES` = rows + 3), `assert!(OP_INFO.len() <= 8)` | compile error |
| Class table | `crates/church-bv/src/classes.rs#Classes::lookup` matches a term by its values, whatever its operators | silent: see "The class table" |
| Supply | `miner/candidates.rs` (the pool's operators, `0..5` and the top words; the candidate filter, `lt` or add); `crates/church-bv/src/streams.rs` (`stream_sets`, `lt_stream_sets`, `top_words`); `held_lt.rs`; `classes.rs#HELD_FILES`; `LT_ON_TOP`; `scripts/gate/streams_ab.sh` | `lt` only |

## The row

A gate (an operator with no state: `and`, `or`, `xor`, and every candidate below) is given by today's fields `name`,
`words`, `prec` and `truth`, with `truth` an option and the `bitwise` flag deleted (a gate is a row that has one). So
the row needs no new field. What changes is that every and/or/xor arm in the table above asks the row:

- bit form, witness and machine step read `truth`, the machine's gate arm ahead of the adder wildcard;
- the Church circuit and its `Gb` witness are built from `truth` by one builder (a two-level case on the operands'
  bits with constant branches collapsed, which gives and, or, xor as today's `Expr`s), witnessed through `good2`.
  The builder replaces the three closed constants and `witnessed`'s `1 | 2 | 3` arm: stage 1 checks derived equals
  old, then deletes old. Circuit and witness are functions of the truth table alone (decision 3): `gate_circuit`
  and `gate_witness` beside `good2` in tatic-wasm, memoized by `gates.rs#constant_n` on the four truth bits, with no
  table and no row index in the kernel. `search.rs#Gates` becomes one `gate(truth, x, y)` with `konst`, `sum3` and
  `maj`, and moves beside `Gb` in `tables.rs`, so `proofs.rs`'s adders use its `sum3` and `maj`; `GoodOps` keeps
  no field, and the repeated `good2` triples (`good_ripple`, `good_lt_word`, `witnessed`, `good_or_bv`) read
  `gate_witness`;
- two predicates, commutes and associates, are computed from `words` at width 3, exhaustively, for every row. The
  three sort copies become one function over `commutes` (add included, as today); the rewriter's swap reads it
  inside the same `o != ADD` branch, and its gate tests, `abstract_atoms` and `add_free` read `truth`; `join_eqs` keeps add's two kinds and offers each gate row the `Bitwise` laws its
  predicates allow (`law_eqs` proves nothing, so the predicate is the check);
- the `[Expr; 8]` types become `[Expr; OP_INFO.len()]` and the zip list a macro over the table. The shape's layout
  becomes a `const fn` of the row count (one root bit a row, the fold's start and width derived), so a ninth row
  moves every folded bit; this lifts the cap, soundness never needed it;
- `words` stays the hot loop, untrusted, tied to `truth` by one generic test at widths 1 to 8;
- a new row's `prec` is free for soundness but orients rules of equal weight (`rules.rs`, the tie-break): it takes
  the `prec` of its spelling's top operator (`xnor`: `xor`'s), ties being tolerated as `shl1` and `shr1` show.

Ids stay `usize` and a row is appended, so `Node` keeps its 32 bytes, the old ids' addresses and hashes do not move and
`Machine::key` keeps old lemma-cache entries valid. The shape is a prefilter that admits false matches and never
loses one, so a new layout cannot change rules or M, but the `match` and `walk` work counts can (inferred; stage 1's
gate records the new baseline, and today's shape test also runs on the layout function at nine rows).

## The class table

`Classes::lookup` finds a term's class by its values and the rewriter replaces the term by the class's
representative, with a kernel-checked law. So a new gate that abbreviates an existing term (`xnor(x, y)` for
`xor(xor(x, y), -1)`) is rewritten back to the old spelling before the miner sees it. `lt` escapes only because the
table enumerates it as a sort of its own. Every gate is an abbreviation (of and, or, xor and -1), and the prior is
against them (`PARKED.md`, "Definitions as an enumerator vocabulary (v0.4's definitions lever)").

- **In the table** (a new last stage of `classes.rs#STAGES`, which leaves every existing representative as it is;
  the first-found table respelled them, and `xnor(x, y)` becoming the normal form was measured under it, 2026-12-08:
  `docs/superpowers/specs/2026-12-08-staged-class-table-design.md`). Counted (`docs/tier-cycle/`, "A ninth operator in the class table is table reach, at a
  17th of size 11's classes (p1, r1, t1, 2026-12-06)"): the table grows 34% and builds in 1.8 s; alone it closes 580
  of the 4000 frozen control laws and none of `held_lt`; 561 of the 580 also close under eight operators at size
  11, which closes 2830 with 17 times the classes. So the gain seen so far is the table's reach, bought cheaply, and
  not yet anything a mined rule over the new name did. The key, the streams and the held files depend on the
  operator list, so both arms of a test must serve and score the same frozen law texts. This is part (b) of
  `PARKED.md`, "Defined operators inside `Term`, and normal forms that fold them", reopened.
- **Kept out.** `lookup` does not look at operators today, so this needs a change no site has: `lookup` (or its
  callers `rep`, `canonical`, `step`, `normalize`) declines a term holding an operator outside `STAGES`, and `twin_key`
  and the stream filters follow. The row needs its own stream sets and held band, as `lt` has (`[row, op]` sets;
  size 11 from four salts). A node whose class
  the table holds returns before any mined rule is tried, so a rule that introduces the new name fires only on
  nodes outside the table, and two spellings of one value coexist (the seam the same parked entry records).

## Order of work

"Same" means rules the same in 9 of 9 loops on the counted gate, with work counts reported.

1. **Gate rows and the cap.** The changes of "The row", with no ninth row. Check: the derived `Expr`s equal the old
   ones for and, or, xor at widths 1 to 8 (one thread: `Expr` is not `Send`); the builder and the two predicates are
   tested with a synthetic gate that neither commutes nor associates; the shape test above; the counted gate: same.
   Dispatch on a ninth id cannot be tested here (a test cannot append to a const table). Stage 1 first turns the
   numeric operator arms into the named constants, which a grep cannot tell from other numbers. Guard:
   `scripts/check/op_site_check.sh` (with its `op_site_check_check.sh`) counts, per file, an operator constant in a
   pattern or a list test (`Node::Op(ADD ..`, `matches!(o, ..)`, `[..].contains(&o)`) and fails over an allowlist
   that only shrinks, seeded with the counts left after stage 1, and on any `OP_INFO[<digit>` or `Node::Op(<digit>`;
   construction (`Term::op(XOR, ..)`), `classes.rs#STAGES`
   and the stream lists are not counted, so stage 2 adds a row's name only there.
2. **The ninth row and the vocabulary test**, by decision 1. Both ways the miner's pool and candidate filter read
   the rows outside the base list, and one test drives the shipped row through every site of the table above.
   In the table: a new last stage of `STAGES` and the key's header regenerated; a serve-from-file path for the served window and the extras
   (`driver/extras.rs`: `window`, `scope_extras`, whose twin filter reads the table), both arms reading one list
   written once by the eight-operator arm, which is stage 1's build; `parse_held` takes a relaxed header; the baked
   held files stay whole (the twin filter keeps all 4000) and the gate's `bands` takes a directory, part of the arm
   cache key; a study script writes the four filtered band files once, from the nine-operator table, into the run's
   folder (not tracked). Check: that
   build serving from the files is the same as serving live. Kept
   out: the `lookup` change, the `lt` supply taking a list of top rows, `HELD_FILES` and the gate scripts, a new
   held band; check: with only `lt` listed, old and new exe under `LT_ON_TOP=1` are the same.

## The vocabulary test

The counted gate over salts 1 to 3, both arms on the same frozen law texts.

- In the table: scored on the control laws the nine-operator table does not close alone (3420 of the 4000, as four
  band files, the set fixed by the nine-operator table and scored by both arms). The table still shortens normal
  forms there, so the measure is the mining drop of an arm k at salt s, summed over the four bands:
  D_k(s) = M with the table alone (the gate's `table` cell, no rules, the same at every salt) minus M with the mined
  rules. Pass: D_9(s) > D_8(s) at each of the three salts, and the sum over salts of D_9 - D_8 is at least 3% of
  the sum over salts of the eight-operator M with rules; the cost in matches and table size is stated. The nine
  table lowers its own table-alone M, so a pass beats that handicap. The 580 and the table-alone M are reported apart.
- Kept out: the row's own band falls at least 20% on every salt (a floor: `lt`'s worst salt) and 30% in all, at no
  more than 1.6x matches at the default extras
  (`lt` at the defaults: 20% to 38% by salt, 31.8% in all, at 1.54x; `docs/tier-cycle/`, "`lt` on top recounted on
  the redrawn `held_lt.txt`: 31.8% and 89.8% (s1, 2026-12-06)"), so a pass only repeats `lt`; the control is
  reported either way (a fall there is the transfer sought, a rise over 3% a failure).

The library's hand-named shift rules exist for and, or, xor only, so a ninth gate starts without them.

Demand in the held files (laws of 1000 holding a subterm equal in value to the candidate; width 4, subterms of size
3 to 9, exactly two variables; the counting scripts were not saved, and the `held_lt` cells are a reviewer's
recount on the file as redrawn by o1):

| Candidate | held_11 | held_13 | held_15 | held_17 | held_lt | Today's spelling |
|---|---|---|---|---|---|---|
| `xnor` | 52 | 87 | 93 | 91 | 7 | `xor(xor(x, y), -1)`; commutes and associates |
| `andn` | 37 | 56 | 66 | 74 | 0 | `and(x, xor(y, -1))`; does neither |

## Open decisions (the user's)

1. In the table, kept out, or neither. Decided 2026-12-06 (v1): stage 1 alone first; the row is decided after it.
2. The first row: `xnor` or `andn`.
3. The owner of the gate witnesses. Decided 2026-12-07 (x1): a memoized function of the truth table beside
   `good2`, the `Gates` trait moved to tatic-wasm ("The row"). Lost: a church-bv type wrapping per-row witnesses
   (the three circuits would exist twice, tied by a test) and a row-indexed `GoodOps` (tatic-wasm cannot see the
   row ids); the trait left in church-bv keeps a second copy of the adder.

## Decision 1 re-read after stage 1 (c2, 2026-12-07; two read-only surveys, nothing run)

Stage 1 landed (`docs/superpowers/plans/2026-12-07-operator-rows-stage1.md`, "Outcome"). Read in the code after it:

- A ninth gate row needs no edit at the bit form, circuit, witness, machine step, sort, gate tests, join laws or
  shape, and none of the guard's 28 allowlisted sites concerns a gate. Three edits fail to compile if forgotten (the
  `[OpInfo; 8]` type, `values.rs#fill_op`'s zip list, the wasm-row test's list). Three are silent if forgotten:
  `classes.rs#STAGES`, `miner/candidates.rs#Pool::new`'s `0usize..5`, and the operator lists of `streams.rs`
  (`stream_sets`, `lt_stream_sets`).
- None of stage 2's serving pieces exists: no serve-from-file path in `driver/extras.rs`, `parse_held` takes the
  exact header only, `streams_ab.sh`'s `bands` reads `crates/church-bv/data` only.
- The in-table test as written cannot tell the name from the table: the nine arm's table also differs (reach,
  respelled representatives, `prec` ties), and no arm has the nine-operator table with the row withheld from the
  miner. An amended pass adds that arm C and asks D_9 to beat both D_8 and D_C.
- Two counts that need no stage 2 code were run on the eight-operator rules of run `2026-12-07-rows1-gate-ab` (d1,
  2026-12-07): they do not end the question, and they show the nine-operator table alone raises those rules' M by
  46% and its own table-alone M by 4%, so "The vocabulary test"'s handicap remark has the wrong sign. Numbers:
  `docs/tier-cycle/`, "A ninth operator before stage 2: the demand ceiling does not rule `xnor` out, and the
  nine-operator table alone moves M by 46% (d1, 2026-12-07)".
- The shared classes' `xnor` spellings account for at least all of the 46% (f3, 2026-12-07): the nine-operator
  table spells 15.7% of the shared classes with an `xnor`, and with the eight-operator spellings kept its M is 2.8%
  below the eight-operator table's under the same rules. Whether the harm is the respelling or the rules' and
  join's blindness to `xnor` is not separated there, and respelling with the eight operators only does not settle
  it (h3, 2026-12-08: `docs/tier-cycle/`, "Respelled with the eight operators only: what the spelling is costs more
  than how many classes change (h3, 2026-12-08)"): `sub` enumerated before `xor` costs 46% with no new operator,
  and operands flipped in 88% of the classes cost 14.5%. A table built in stages under a declared order was spiked since (l1, 2026-12-08) and landed
  (`docs/superpowers/specs/2026-12-08-staged-class-table-design.md`): with it a row added as a later stage respells
  nothing. Two ways on were named before it: mine every rule again, or a table that
  keeps stored spellings when a row is added. Numbers: `docs/tier-cycle/`, "The 46% is respelling: with eight-operator spellings kept, the nine-operator
  table lowers M by 2.8% (f3, 2026-12-07)".

## End-state fit

- Changed in place: the rows of "The sites", each literal arm for and, or, xor replaced by a read of the row, in
  `crates/church-bv/src/rewrite/term.rs` and the files that table names. New, beside `OP_INFO`: the gate builder,
  the two predicates, the one commutative sort. Deleted: the `<= 8` assert, the `[Expr; 8]` types, the `bitwise`
  flag, the three sort copies and `join_eqs`'s list, the three closed gate constants' use in church-bv; with a
  second top row, `LT_ON_TOP` as a boolean.
- Docs with the commits: `docs/TOUR.md` (the operator table and glossary), `docs/learned-vs-fixed.md` when a row is
  added, `ROADMAP.md` (a milestone line once decision 1 is made), and the `PARKED.md` entries below when this spec
  turns `active`.

## Parked

- `PARKED.md`, "Operator rows beyond gates: stateful, unary and miner-proposed rows".
- `PARKED.md`, "A ninth church-bv operator row and the vocabulary test (stage 2 of the operator rows)".
- `PARKED.md`, "Operators as an `enum Op`, with their bit-level and kernel forms in the rows": narrows to the id
  type alone once stage 1 lands.

## Not verified

- The time and memory of a new held band (`held_lt`'s regeneration peaks at 6.3 GB since o1).
- That no output order depends on a term's address (only the shape grouping was read).
- The kernel proof of a replacement by a ninth gate, and the loops' memory and job CPU under a 34% larger table.
- `andn` in the table: every table count is `xnor`'s.
