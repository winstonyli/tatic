---
status: active
---

# Bit operators: an operator is a row, and a comparison answers a word

The design for milestone v0.16 of `ROADMAP.md` ("Bit operators with a named workload"). Its measurements are in
`docs/runs/2026-12-26/cmp_value_spikes.txt`; only the numbers a choice rests on are repeated here.

## The problem

The source language has eight operators (`add sub mul div mod lt le eq`), each a variant of the enum `PrimOp`
(`crates/tatic/src/lang/term.rs`) that names a row of the machine table (`crates/tatic-wasm/src/wasm.rs#table`). The
25 Hacker's Delight routines of `docs/corpora/hd-own/cases.txt` need `and`, `or`, `xor`, a shift each way and an
unsigned less-than, and two of them ("min via lt mask", "max via lt mask") use a comparison as a number:
`xor(y, and(xor(x, y), sub(0, lt(x, y))))`. Two things stand in the way.

1. **A comparison is a second kind of value.** The machine has two stack kinds, a word (`K::W`) and a bit (`K::B`). A
   comparison row answers a bit, only `if` takes a bit, and so a comparison is legal only as the condition of an `if`
   and nothing else is legal there. That one split is behind `Class::Bit`, `Src::cond`, `is_comparison`, the decline
   causes `Why::CmpValue` and `Why::Cond`, and the fields `cmp, a, b` of the IR's `Node::If`.
2. **An operator is written down twice.** The table has rows `shl`, `shr_u`, `or` and `lt_u` that no source term can
   name, because `PrimOp` is a second, hand-kept list (the enum, its `name` match, `ALL`). `and` and `xor` have no row.

## The design

### 1. A comparison answers a word (stage A)

`lt`, `le`, `eq` and `lt_u` become `Class::Word` rows. Each circuit answers the word 0 or 1, the comparison's bit
zero-extended. A row's printed text becomes the compare followed by `i64.extend_i32_u`, so `print_body` prints a
row's line as one or more instructions.

The machine's `If` pops a word and takes the first arm when it is not zero; the source reading's `Src::If` states the
same. It is printed as `i64.const 0`, `i64.ne`, `if`.

Deleted: `Class::Bit`; `K::B`; the `Prog` constructor for a bit leaf (11 become 10); `Src::cond`; `is_comparison`;
`Why::CmpValue` and `Why::Cond`; the two comparison rules of `ir.rs#check_node`; the class argument of
`lower_wat.rs#row_of`. `Node::If` holds a condition node (`cond, then, els`) in place of `cmp, a, b`. The goldens
`rejects_a_comparison_used_as_a_value.wat` and `rejects_a_non_comparison_condition.wat` go.

What a user can write afterwards that was declined before: a comparison anywhere a number goes
(`(sub 0 (lt x y))`), and any number as a condition (`(if x a b)`). Typing and `eval` already take both.

The circuits are those of `docs/runs/2026-12-26/patches/cmp_value_general.patch`, whose gate work this design was
chosen on: the nonzero test `not (eq_bv x 0)` and a helper `zext_cmp` over the four compares. `lt_word` (which church-bv calls) and
`nonzero_second` (the `mod` row's domain; the same test on its second operand) are restated through the new helpers
only if their terms stay identical. The patch's edit to `SEnv::call_dyn`
(`crates/tatic-wasm/src/machine/statement.rs`) is not taken by default: the spike restated the "is this index my own"
test without first trying the gate. It is made only if the gate does not accept without it, and is then part of
the statement the gate proves (see "What is trusted").

`every_row_has_an_operator_swap_mutant` gets in this stage only the edit that keeps it true (its class filter and
its pairs, now within one class); section 4 replaces it in stage B.

With one kind left, `K` is deleted in a commit of its own after the stage's goldens are regenerated (the shape check
counts depth); that commit must leave every golden unchanged.

### 2. An operator is a row (stage B)

`PrimOp` becomes a handle on a table row: a `Copy` value in `term.rs` that holds the `&'static Row`, equal when the
names are equal, printed as the row's name. Its functions: `named(&str)` (public; the row of that name if it is an
operator), `name()`, `row()`, and `value()` (still the one place the row's value function is called; the spelling
`row().value` stays, so `scripts/check/row_value_check.sh` guards it as before). The source operators are **every
`Class::Word` row of the table**, read through the existing `Table::names()` and `Table::row()`; after stage A that is
the one class whose rows take two words and answer one. The reader (`syntax.rs#op_named`), the operator table tests and
the mutant test read the operators that way, and test code names an operator by `named`.

Deleted: the enum and its discriminants, `PrimOp::ALL`, the `name` match, the cached row array, and the note in
`wasm.rs` that some rows have no source operator.

A term's hash takes the operator's **name** where it took the enum's discriminant byte. The name is the row's
identity already; a byte would be a second identity kept per row.

Two rows are added after `or`: `and` and `xor`, with the circuits `bitwise(n, AND_TRUTH)` and `bitwise(n, XOR_TRUTH)`
(the builder `or_bv` uses), printed `i64.and` and `i64.xor`. The table's Word rows are then the 14 operators
`add sub mul div mod lt le eq lt_u shl shr_u or and xor`, and the six new names are reserved words. church-bv's test
`op_info_words_match_the_wasm_rows` names the two new rows where it has `None`.

### 3. The corpus is read as source text (stage B)

Test code in `crates/tatic/src/testing/` bakes in `docs/corpora/hd-own/cases.txt` (`include_str!`, as church-bv bakes
the same file; no crate edge between tatic and church-bv) and translates each case to the prefix text of
`docs/syntax.md`. Blank lines and `#` lines are skipped, each other line is `name<TAB>term`, and there must be 25. The
translation is recursive over the term: `f(a, b)` becomes `(f a b)`; `shl1(a, 0)` becomes `(shl a 1)` and `shr1(a, 0)`
becomes `(shr_u a 1)`; `lt` becomes `lt_u`; the term is closed with `(lam (..) ..)` over the variables it uses, in the
order `x y z`. Anything else (an unknown operator, a second operand of `shl1` or `shr1` that is not `0`) is an error
naming the line.

One test (in `crates/tatic/src/jit/`, on a `CHECK_STACK` thread) takes each of the 25 through `JitEngine`, requires that it was installed (one compiled entry, none
interpreted or declined), calls it on every tuple of a fixed set of edge words at its arity, and requires the
interpreter's answers. It is the first thing stage B's plan builds after the handle, the swap test and the rows, because
whether all 25 are accepted inside the gate's work cap at 64 bits is not measured. A routine that is not installed is
a decision for the user (raise the cap, restate the routine, or narrow the milestone), not the builder's. The test
runs by default if it takes a few seconds; if more, it is `#[ignore]` and runs with the operator table tests.

### 4. Every operator has a swap mutant (stage B)

`gate_mutants.rs#every_row_has_an_operator_swap_mutant` uses one carrier for every operator, `(lam (a b) (OP a b))`,
which today's test already builds for `div`: OP's row in its code is swapped for the next operator in table order, and
the gate must answer `Rejected`. A straight-line carrier with no identity operand cannot meet the swap that is the
same function (`PARKED.md`, "The gate's time on an operator swap that changes nothing"), which is why today's test
pins census carriers; swaps inside recursive census terms stay covered by `real_term_controls_are_rejected` and
`no_loop_spike_controls_are_rejected`. Deleted: `uncarried`, the `carrier` match and its pins, the asserted list of
row names, and the arms for `lt_u`, `div` and `eq`.

### What is trusted

Unchanged in kind: that a row's printed text means the row's circuit. Two printed forms are new: a compare followed
by `i64.extend_i32_u` is the 0/1 word, and `i64.const 0`, `i64.ne`, `if` is "the first arm unless zero". Each is run
in wasmtime against `eval` by a test that runs by default: the first by `op_table_agrees_at_n64_on_edges` (for
`lt_u`, from stage B, when the tests read the table), the second by a new test of `(if x a b)` with x among 0, 1, -1,
2^32 and the least `i64`. The two full operator table tests (`#[ignore]`; seconds and under a minute) run at each
stage's "Done when" and before the tag.

Stage A removes the one place the shape check told an `i32` from an `i64` (a compare's bit); a compare now prints as
an `i64`. The check still rejects underflow, an arm that does not leave one word, an unknown row, a bad operand and a
bad call count. A module that wasm validation refuses is still stopped at install (`JitEngine::instantiate`, counted
as `FailedVerification`); `PARKED.md`, "A module that is not valid wasm can be `Accepted`", is unchanged by this.

The source reading is part of what the gate proves. Its `If` now tests a word for nonzero; if the `call_dyn` edit of
section 1 is made, its own-index test changes with it.

## Costs and risks

- **Gate work** (stage A): every line of the two gate-work goldens moves, within 0.94 to 1.03 of before on build and
  0.98 to 1.065 on check over the census (medians 0.99 and 1.01). A count pinned in `tests/compile_fuzz.rs` that moves
  with it is reported, not pinned again unread.
- **Emitted wasm** (stage A): each `if` gains three lines (19 golden `.wat` files). wasmtime compiles both forms to
  the same native code on the six terms measured; other `if` shapes were not measured.
- **Every term with an operator changes hash** (stage B). Nothing under `crates/` stores a term hash and no golden is
  keyed or ordered by one, so the check for stage B is that every golden that existed before it is byte-identical. The
  two `#[ignore]` replays (`census_replay`, `census_containment`) assert each row's stored hash, so a dated census file
  with hashes (`docs/runs/2026-12-11/census-fr.tsv` and the like) fails at its first row with an operator, and no tool
  at HEAD writes a new one. That is parked, trigger "a gate change that needs a per-term A/B over the census rows".
- **Thirteen of section 4's 14 runs are new**: only `div` has the generic carrier today; `mod` to `lt`, `eq` to
  `lt_u` and `lt_u` to `shl` replace today's pairs, and the five from `shl` on are new. The plan runs them before the routines' test (12 with the handle, 14 with the rows); a pair not rejected at the layer the
  test asserts, or not settled, comes back as a decision.
- **`typed_family.txt`** holds `25 declined Outside(CmpValue)`. Its ignored test is run in stage A: those terms must
  come out accepted or not covered, with no `Rejected` and no new cause, before the file is recorded again (and the generator's `CMP_PERCENT` comment
  corrected).
- **The fuzz families** (`testing/fuzz_gen.rs`, `testing/ir_fuzz.rs`, `tests/syntax_fuzz.rs`) keep their operator
  lists and draw order, so pinned draws do not move. Drawing the new operators and comparisons as values is parked in
  stage B's commit, trigger "a decline or a bug the 25 routines and the operator table tests did not reach".

## Approaches

Searched: for each piece, what would let it not exist. Removed from earlier drafts: a row iterator (`names()` serves),
a carrier search and the pinned carriers (one generic carrier), a second zero-extension helper, a terminator byte in
the hash. Kept: a second printed instruction on a comparison row (wasm's compare answers an `i32`).

**A comparison as a value** (decision d1; both forms spiked on 774bdb60):

- **A comparison answers a word; `if` tests a word** (chosen; no surveyed compiler to wasm does this, since wasm's own
  compare answers an `i32`). Con: a guarded site per comparison (check up to 6.5% on one census row).
- **A widening row where a comparison is a value.** Existing terms' wasm stays byte-identical, but it adds a class, a
  12th constructor (at least +73 build and +34 check on every gate run, up to +460 and +98), a row that prints the
  same text as `extend`, and a rule of position the compiler and the gate must apply alike; `(if x a b)` stays
  declined. It adds where the other deletes, and gate work does not separate them.
- **Rewrite `(lt a b)` as a value to `(if (lt a b) 1 0)` before compiling.** No machine change, but the split stays,
  and on the one pair measured the value form is cheaper (20% build, 12% check).

**An operator's identity in a term's hash:**

- **The row's name** (chosen, the user's decision of 2026-12-26; from this code: the name is the only identity a row
  has). Con: the replays above.
- **A byte kept per operator.** The dated files keep replaying. Con: the byte needs a home, a field of `Row` that
  only tatic's hash reads or a list of names in byte order in tatic, the list section 2 deletes.

**What a `Term` holds for an operator:**

- **The handle `PrimOp`** (chosen, the user's decision of 2026-12-26). The type says "a Word row", checked once in `named`; the `value` guard is
  untouched.
- **The row itself**, with `Eq` by name on `Row` in tatic-wasm. One type and three functions fewer. Con: any row
  (a constant, a load) fits a `Term` unless each constructor asserts the class, and the `value` guard's pattern
  changes.

**Where the 25 routines live:** read from their file (chosen), or 25 census rows of `samples.rs` with a baseline and a
work line each, which would be a second copy of text that church-bv already reads from the file.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| Comparisons as Word rows, `If` on a word | `tatic-wasm`: `encoding/gates.rs`, `wasm.rs`, `machine.rs`, `machine/prog.rs`, `machine/source.rs`, `print.rs` | bit rows, `If` on a bit | `Class::Bit`, `K`, the bit leaf constructor, `Src::cond` |
| Any node as a condition, a comparison as a value | `tatic`: `jit/compile.rs`, `jit/ir.rs`, `jit/lower_wat.rs`, `jit/shape.rs`, `gate.rs`, `verify/decompile.rs` | `Node::If { cmp, a, b, .. }` | `is_comparison`, `Why::CmpValue`, `Why::Cond`, two rules of `check_node`, two `rejects_*` goldens |
| `PrimOp` as a row handle, hash by name | `tatic`: `lang/term.rs`, `lang/syntax.rs` | the enum | the discriminants, `ALL`, the `name` match, the cached row array |
| Rows `and`, `xor` | `tatic-wasm`: `wasm.rs`; `church-bv`: `rewrite/term.rs` (its test) | two `None` entries | the "no source operator" note |
| Corpus reader, the 25-routine test | `tatic`: `testing/` | nothing | nothing |
| One generic swap carrier | `tatic`: `gate/tests/gate_mutants.rs` | the pinned and local carriers | `uncarried`, the `carrier` match, the asserted name list, three arms |

Tests that pin the old declines, kinds, row counts and operator names change with the code that makes them false; the
plan lists them from the spike patch and the compiler's errors. `every_prim_op_with_a_row_names_it` is deleted (it
tests the enum's order).

Docs, in the commit that makes each false: `docs/syntax.md` (reserved words, the operator list, and the sentence that
a new operator needs no reader edit, which becomes "the reader asks `PrimOp::named`"), `docs/proven.md`,
`docs/TOUR.md` (`tour_check.sh` must pass), the repl's help text. `PARKED.md`: stage A deletes "A comparison as a
value is outside the compiled fragment" and "Guard Bit sites" and adds the measured cost of a guarded comparison to
"Fold total-row guards"; stage B rewords "Op identity: a name into the row table, or the row's meaning" (the name is
taken; the operator as a term stays parked), rewords the evidence of "The gate's time on an operator swap that changes nothing", and adds the two
entries named under "Costs and risks"; "Widening the compilable fragment: more primitives" goes at the tag. No new
guard: the operator list is the table, so there is no second list to drift.

## Stages

Each stage's suites are `cargo test -p tatic -p tatic-wasm -p church-bv` (library and `tests/`), the two ignored
operator table tests, and `bash scripts/check/all.sh`.

- **A. A comparison answers a word**, on the present enum. Done when: the suites pass; the regenerated gate-work
  goldens equal the spike's line for line (without the `call_dyn` edit: no line higher than the spike's in build
  or in check); the `(if x a b)` test passes; `typed_family.txt` is recorded again as
  above.
- **B. An operator is a row.** The handle, the hash, the reader and the generic carrier (the old swap test's lists
  cannot stay true across the handle); rows `and` and `xor`; then the 25-routine test. Done when: the suites pass; every golden that existed before B is byte-identical; the
  milestone's "Done when" holds (`ROADMAP.md`), with the swap mutant shown for all 14 operators, not only the six new.

A goes first because after it "operator" has a one-line definition (a Word row) and the sites B ports no longer branch
on a comparison.
