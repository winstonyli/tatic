---
status: done
---

# Operator rows, stage 1: gate rows and the cap Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** every derived form of church-bv's three gates (bit form, circuit, witness, machine step, value form, the
commutative sort, the join laws, the shape) is read from its `OP_INFO` row, with no ninth row added and the counted gate
"same".

**Architecture:** a gate is a row whose `truth` is `Some(u8)` (a 4-bit truth table); tatic-wasm builds its circuit and
`GoodBool` witness from that byte alone (`gate_circuit`, `gate_witness`, memoized by `constant_n`), and the `Gates`
trait moves beside `Gb` as one `gate(truth, x, y)`. church-bv reads the row at every site the spec's table names;
commutes and associates are computed from `words`; the shape layout and the `[Expr; N]` types follow the table's length.

**Tech Stack:** Rust (workspace crates `tatic-wasm`, `church-bv`), bash and perl guards under `scripts/check/`.

**Spec:** `docs/superpowers/specs/2026-12-06-operator-rows-design.md` ("The row", "Order of work" item 1, "End-state fit").

## Global Constraints

- Spec "Non-goals" bind.
- `Expr` is not `Send`: every equality test runs on one thread, inside `tatic_kernel::scoped`. `tatic_kernel::normalize`
  takes `&Expr`.
- Tracked text is CRLF in the work tree (`core.autocrlf=true`, `.sh` is LF by `.gitattributes`): change files with the
  Edit tool, never `sed -i`, never `cargo fmt` (it reflows untouched lines).
- Every cargo run of over about a minute goes through the wrapper, pinned and capped, in its own target dir (from bash):
  `export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-rows1"; powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name rows1-<task> -Affinity CFF -Command "cargo test -j 10 -p <crate> --lib <filter>"`.
  Below, "run (wrapper)" means this form. Rows it writes to `docs/runs.md` are reported by run id; Task 5 Step 5 commits them.
- Commits use explicit pathspecs, never `git add -A` (other sessions may leave files in the tree); check
  `git diff --stat -- <the paths>` first, in every task's commit step. At planning the plan file was the only
  uncommitted file, and the spec's decisions (v1, x1) were already committed (8c27da6e).
- New tests go only into the test files each task names (all exempt from `test_placement_check.sh`).
- Before each commit: `bash scripts/check/all.sh` (it runs every guard, `tour_check`, `one_prover_check` and
  `size_check` included; `rewrite/join.rs`, 913 lines, is near the 1000-line limit).
- Record the base commit at the start (`git rev-parse HEAD`): it is arm A of Task 5. Also run both
  `--lib` suites once at the base and record their pass counts: later tasks' counts are stated against the previous
  task's commit.

---

## End-state fit

| Change | Target location | Replaces | Deletes |
|---|---|---|---|
| Truth tables as data | `crates/tatic-wasm/src/encoding/gates.rs`: `AND_TRUTH`, `OR_TRUTH`, `XOR_TRUTH: u8`, `truth_bit` | the three `fn(bool,bool)->bool` truth fns | `and_truth`, `or_truth`, `xor_truth` |
| Gate circuit builder | `gates.rs#gate_circuit`, `gates.rs#gate_app` | the closed constants | `and_`, `or_`, `xor_` (`and`, `or`, `xor` become one-line `gate_app` calls) |
| Gate witness | `crates/tatic-wasm/src/encoding/good.rs#gate_witness` | the repeated `good2` triples | the triples in `good_ripple`, `good_lt_word`, `good_or_bv`, `GoodOps::new`, `witnessed`'s `1 \| 2 \| 3` arm |
| Word-wide gate | `crates/tatic-wasm/src/encoding/proofs.rs#bitwise` (second parameter a truth table), `#good_gate_bv` | `good_or_bv`; `ops_for`'s three `bitwise` closures | `good_or_bv`, the closure parameter (`or_bv` stays: `wasm.rs`'s circuit row) |
| One gate trait | `crates/tatic-wasm/src/encoding/tables.rs#Gates` (`gate`, `konst`, default `sum3`, `maj`) | `search.rs#Gates` (and/or/xor) | `GoodOps`'s fields, `new`, `go`, `and`, `or`, `xor`, inherent `sum3`, `maj`; `impl Gates for GoodOps` in `search.rs`; `StepProof.gops` |
| The row | `crates/church-bv/src/rewrite/term.rs#OP_INFO`: `truth: Option<u8>` | the `bitwise` flag | `bitwise`, `no_truth`, `BIT_OPS`, `BitOp` |
| Predicates and the one sort | `term.rs`: `props`, `OP_PROPS`, `commutes`, `associates`, `Term::sort_root`, `Term::sorted` | `[ADD, AND, OR, XOR]` three times, `join_eqs`'s `[AND, OR, XOR]` | `twin_key`'s nested sort and its root closure, `held_lt.rs`'s `sorted` |
| Sizes from the table | `term.rs#side_bit` (reads `OP_INFO.len()`; `CLASSES` already does) | `[Expr; 8]` (3 sites), the literals 8 and 53 | `assert!(OP_INFO.len() <= 8)` |
| Sites read the row | `term.rs#Term::bit`, `ops_for`; `machine.rs#term_gb`, `Machine::step`, `pos_bit`; `plan.rs#witnessed`; `rewriter.rs#rewrite_uncached`, `abstract_atoms`; `join.rs#join_eqs` | the numeric gate arms and hand lists | the arms and lists |
| Guard | `scripts/check/op_site_check.sh`, `op_site_check_check.sh`, `op_site_allowlist.txt`, a `CLAUDE.md` line | nothing | nothing |
| Docs | `docs/TOUR.md` and `PARKED.md` (Task 2); `ROADMAP.md` untouched (a v1 line is the user's call) | stale wording | stale `PARKED.md` claims (Task 2 Step 3) |

Nothing is added to church-bv outside `term.rs` except reads of the row. `classes.rs#OPS`, the miner's pool order and
the stream lists stay as they are (construction lists, stage 2). The free `sum3`, `maj` over `Expr` in `tables.rs`
(used by `assoc_side` and `laws.rs`) stay beside the trait's `&S` defaults (Deviation 2).

## Deviations from the spec

1. The zip list in `values.rs#fill_op` stays hand-written, not a macro over the table (the spec's wording): its type
   `[fn ..; OP_INFO.len()]` already fails to compile when the lengths differ, so a ninth row costs one edit there.
2. The free `sum3`, `maj` over `Expr` stay beside the trait defaults: two copies of the adder formulas remain (an
   `Expr`-valued `Gates` impl would delete the free pair; the user's call).
3. No nine-row shape test (the spec's wording): no ninth row is built, and `side_bit` reads `OP_INFO.len()`, so
   `shapes_hold_every_bit_a_matching_pattern_needs` already runs at the real layout.

4. The spec's first step, the numeric operator arms to named constants, is merged into Task 2 (it rewrites the same
   arms for the row), not a commit of its own; Task 2 is one larger, less bisectable commit.

Deviations 1 to 4 need the user's acknowledgement before Task 1 starts.

---

### Task 1: The falsifier: circuit and witness from a truth table

**Files:**
- Modify: `crates/tatic-wasm/src/encoding/gates.rs` (add consts and two fns beside `and_`; old code untouched)
- Modify: `crates/tatic-wasm/src/encoding/good.rs` (add `gate_witness` beside `good2`)
- Modify: `docs/superpowers/plans/2026-12-07-operator-rows-stage1.md` (`status: active`: work starts here)
- Test: `crates/tatic-wasm/src/encoding/tests.rs` (the generation test's `and_()` lines stay until Task 2 retargets them)

**Interfaces:**
- Produces: `pub const AND_TRUTH: u8 = 0b1000; pub const OR_TRUTH: u8 = 0b1110; pub const XOR_TRUTH: u8 = 0b0110;`
  `pub const fn truth_bit(tt: u8, a: bool, b: bool) -> bool` (bit `(a << 1) | b` of `tt`);
  `pub fn gate_circuit(truth: u8) -> Expr`; `pub fn gate_app(truth: u8, a: Expr, b: Expr) -> Expr` (`app2` of the circuit);
  `pub fn gate_witness(truth: u8) -> Expr` (the proof half of `good2`).

- [ ] **Step 1: Write the failing tests** in `tests.rs` (`gate_rows_build_todays_gates` is deleted in Task 2, the other stays). Copy helper forms
  (`bit`, `ck`, `bool2`) from the neighbouring tests; `normalize` takes a reference:

```rust
/// Derived equals today's: circuit, witness (`good2`'s proof half) and word-wide form at widths 1 to 8 (the spec's
/// check, while the old side exists). Task 2 deletes this test with `and_`, `or_`, `xor_`.
#[test]
fn gate_rows_build_todays_gates() {
    tatic_kernel::scoped(|| {
        let olds: [(u8, fn() -> Expr, fn(Expr, Expr) -> Expr, fn(bool, bool) -> bool); 3] = [
            (AND_TRUTH, and_, and, and_truth),
            (OR_TRUTH, or_, or, or_truth),
            (XOR_TRUTH, xor_, xor, xor_truth),
        ];
        for (tt, old, old_app, old_truth) in olds {
            assert!(gate_circuit(tt) == old(), "circuit of {tt:#06b}");
            assert!(gate_witness(tt) == good2(&old_app, &old_truth).0, "witness of {tt:#06b}");
            for n in 1..=8 {
                assert!(bitwise(n, &|a, b| gate_app(tt, a, b)) == bitwise(n, &old_app), "{tt:#06b} at width {n}");
            }
        }
    })
}

#[test]
fn every_truth_table_builds_a_checked_gate() {
    for tt in 0u8..16 {
        tatic_kernel::scoped(|| {
            for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
                assert_eq!(tatic_kernel::normalize(&gate_app(tt, bit(a), bit(b))), bit(truth_bit(tt, a, b)), "{tt:#06b} at {a} {b}");
            }
            let (_, ty) = good2(&|a, b| gate_app(tt, a, b), &|a, b| truth_bit(tt, a, b));
            ck(&format!("gate_witness {tt:#06b}"), &gate_witness(tt), &ty);
        })
    }
}
```

- [ ] **Step 2: Run them to see them fail.** `cargo test -p tatic-wasm --lib -- gate_rows_build every_truth_table`
  (run (wrapper), `-Name rows1-t1-red`). Expected: compile error, `gate_circuit` not found.
- [ ] **Step 3: Implement** the Interfaces above. `gate_circuit` builds through `constant_n(build, truth as usize)`:
  the body (in `bool2`'s binder order) is a two-level case on `a` then `b`; a `b`-level node collapses to its leaf when
  both leaves are equal, the `a` level never does (the first test checks it against `and_`, `or_`, `xor_`). The bound
  `truth < 16` is stated once, in `gate_circuit`'s doc comment (the memo key is `truth as usize`). `gate_witness` is `good2`'s proof half,
  memoized through `constant_n` (a non-capturing `fn(usize) -> Expr`: it casts `n as u8` and calls `good2` with the
  `&dyn Fn` closures inside). `gate_circuit` and `gate_witness` are two distinct fns (the memo is keyed by function
  address). `constant_n` reuses the `CONSTANTS` thread-local, so `job/tests.rs#hidden_state_is_classified`'s `THREAD_LOCAL`
  list needs no change.
- [ ] **Step 4: Run them to see them pass.** Same command. Expected: both pass. The `ck` line is the real check on the witness
  (`good_gate_bv`'s witness is checked in Task 2 by `or_of_disjoint_vectors_adds_in_to_n` and `add_preserves_goodness`).
  **If a test fails, stop: report the differing `Expr` and do not start Task 2** (the spec's premise is that derived
  equals old).
- [ ] **Step 5: Commit.** Set the plan's `status: active` (the spec's own flip is the user's); then
  `git add crates/tatic-wasm/src/encoding/gates.rs crates/tatic-wasm/src/encoding/good.rs crates/tatic-wasm/src/encoding/tests.rs docs/superpowers/plans/2026-12-07-operator-rows-stage1.md`;
  `git commit -m "rows1 t1: gate_circuit and gate_witness from a truth table equal today's and, or, xor"`.

### Task 2: One `Gates` trait; the row's `truth` drives bit form, step, witness and circuit

One commit: the trait moves and church-bv reads the row in the same change, so no call site is rewritten twice (the
tatic-wasm half alone would not compile church-bv: `GoodOps` loses `and`, `or`, `xor`, and the trait leaves `search.rs`).

**Files:**
- Modify: `crates/tatic-wasm/src/encoding/tables.rs` (trait, `GoodOps`)
- Modify: `crates/tatic-wasm/src/encoding/gates.rs` (delete `and_`, `or_`, `xor_`, `and_truth`, `or_truth`, `xor_truth`; `and`, `or`, `xor` call `gate_app`; its `bitwise(n, &xor)` caller at line 168 passes `XOR_TRUTH`)
- Modify: `crates/tatic-wasm/src/encoding/good.rs` (`good_ripple`, `good_lt_word` read `gate_witness`)
- Modify: `crates/tatic-wasm/src/encoding/proofs.rs` (`bitwise(n, truth: u8)`; `or_bv` passes `OR_TRUTH`; line 477's `bitwise` passes `XOR_TRUTH`; `good_or_bv` renamed `good_gate_bv(truth, n)`, its one caller `or_disjoint_proof` passes `OR_TRUTH`; `add_assoc_proof`'s `GoodOps::new()` at 338 becomes `GoodOps`, its `gops.sum3/maj` calls at 391 to 394 are now the trait's)
- Modify: `crates/church-bv/src/search.rs` (trait and `impl Gates for GoodOps` removed; `Bools` implements the moved trait; `twin_key` untouched until Task 3)
- Modify: `crates/church-bv/src/machine.rs` (`term_gb`, `Machine::step`, `pos_bit`; delete `BitOp`, `BIT_OPS`; delete `StepProof.gops`, its constructor line, and pass `&GoodOps` at the two `step` calls, lines 340 and 517)
- Modify: `crates/church-bv/src/rewrite/plan.rs` (`witnessed`, incl. its `0 4 6 7` arms to `ADD SUB SHL1 SHR1`) (`rewrite/laws.rs` needs no change: `Gates` arrives
  through its existing glob import, `maj` and `sum3` stay)
- Modify: `crates/church-bv/src/rewrite/term.rs` (`OpInfo`, `info`, `OP_INFO`, `ops_for`, `Term::bit`, `Term::add_free`)
- Modify: `docs/TOUR.md` (same commit, see Step 3), `PARKED.md` (see Step 3)
- Test: `crates/tatic-wasm/src/encoding/tests.rs`, `crates/church-bv/src/machine/tests.rs`, `crates/church-bv/src/rewrite/tests/values.rs`

**Interfaces:**
- Consumes: Task 1's names; `term.rs`'s `ADD AND OR XOR SUB LT SHL1 SHR1: usize` (ids 0 to 7).
- Produces, in `tables.rs`:

```rust
pub trait Gates {
    type S: Clone;
    fn gate(&self, truth: u8, x: &Self::S, y: &Self::S) -> Self::S;
    fn konst(&self, b: bool) -> Self::S;
    fn sum3(&self, a: &Self::S, b: &Self::S, c: &Self::S) -> Self::S {
        let ab = self.gate(XOR_TRUTH, a, b);
        self.gate(XOR_TRUTH, &ab, c)
    }
    fn maj(&self, a: &Self::S, b: &Self::S, c: &Self::S) -> Self::S {
        // today's search.rs default body, each and/or/xor call becoming gate(AND_TRUTH / OR_TRUTH / XOR_TRUTH, ..), same order
    }
}
pub struct GoodOps; // impl Gates: `gate` is today's `go` with `gate_app` and `gate_witness(tt)`; `konst` is today's `impl Gates for GoodOps`
```

  In `term.rs`: `OpInfo { name, carries, shift, prec, truth: Option<u8>, words }` (`bitwise` deleted; every former
  `bitwise` read is a `match OP_INFO[o].truth { Some(tt) => .., None => .. }`, no accessor). Rows: `and`
  `Some(AND_TRUTH)`, `or` `Some(OR_TRUTH)`, `xor` `Some(XOR_TRUTH)`, the rest `None`. `and(a, b)`, `or(a, b)`,
  `xor(a, b)` stay as functions (hundreds of construction callers). `Bools::gate` is `truth_bit(truth, *x, *y)`.
  `Machine::step` (`o` is `&usize`) becomes `match OP_INFO[*o].truth { Some(tt) => g.gate(tt, &x, &y), None => match *o
  { SHL1 => { delay cell as today }, _ => { adder as today } } }`: the numeric `6 =>` becomes `SHL1`, and in the adder
  arm today's `*o >= 4` (SUB and LT are the only ids reaching it) becomes `*o != ADD`.

- [ ] **Step 1: Change the tests first.** `tests.rs`: delete `gate_rows_build_todays_gates` (its old side goes);
  `constants_are_built_once_per_generation` is retargeted, not trimmed: every `and_()` becomes `gate_circuit(AND_TRUTH)`
  (`fresh` is the same `bool2` body, so the structural comparison stays valid; the panic text becomes "a gate is a
  lambda"); `add_preserves_goodness` keeps its closures. Add (only the `sum3` and `maj` defaults are new here; the gates
  themselves are Task 1's `every_truth_table_builds_a_checked_gate`):

```rust
#[test]
fn good_ops_match_plain_gates() {
    tatic_kernel::scoped(|| {
        let bits = [false, true];
        for (a, b, c) in bits.iter().flat_map(|&a| bits.iter().flat_map(move |&b| bits.map(|c| (a, b, c)))) {
            let [ga, gb, gc] = [a, b, c].map(|v| GoodOps.konst(v));
            assert_eq!(tatic_kernel::normalize(&GoodOps.sum3(&ga, &gb, &gc).e), bit(a ^ b ^ c));
            assert_eq!(tatic_kernel::normalize(&GoodOps.maj(&ga, &gb, &gc).e), bit((a & b) | (c & (a ^ b))));
        }
    })
}
```

  `machine/tests.rs` `plain_steps_match_the_kernel_gates`: `GoodOps::new()` becomes `GoodOps`. `rewrite/tests/values.rs`
  `operators_match_a_bit_at_a_time`: its `by_bits` replaces the `"and"`, `"or"`, `"xor"` arms with
  `let r = match OP_INFO[o].truth { Some(tt) => truth_bit(tt, a, b), None => match name { ... } };` (no new test: the
  existing loop already runs every row through `zip_op` on `u8` and `u128` at widths 1 to 8, so it ties `words` to
  `truth` and keeps `zip_op` covered per row; this edit compiles only after the change, so it is part of Step 2's red
  state). Stability: `machine/tests.rs#tree_proof_terms_are_pinned` (term sizes and a digest of the `shared_lemma` keys)
  must stay green unchanged; a re-pin means Task 1's equality is false, so stop and report. The `gbit{n}_{o}` to
  `gbit{n}_{tt}` memo key is process-local (`plan.rs#memo`), and `lemma_cache` keys on the exe's hash, so no persisted
  key moves. Witness checks: `or_of_disjoint_vectors_adds_in_to_n` and `add_preserves_goodness`.
- [ ] **Step 2: Run to see them fail.** `cargo test -p tatic-wasm --lib`, then `cargo test -p church-bv --lib` (run
  (wrapper), `-Name rows1-t2-red`). Expected: compile errors (`GoodOps.konst`, `truth` is a fn).
- [ ] **Step 3: Implement.** Grep before and after:
  `grep -rn "GoodOps\|gops\|and_()\|or_()\|xor_()\|good_or_bv\|BIT_OPS\|BitOp\|and_truth\|or_truth\|xor_truth\|bitwise(\|OP_INFO\[.\]\.truth" crates tools`
  (read at planning: `bitwise`'s callers are all gates; `and_`/`or_`/`xor_` have no users besides `and`, `or`,
  `xor`, the generation test and `gate_rows_build_todays_gates`; `BitOp`/`BIT_OPS` only `pos_bit`). Delete: the free-standing `and_`, `or_`, `xor_`; the
  three truth fns; `GoodOps`'s fields, `new`, `go`, `and`, `or`, `xor`, inherent `sum3`, `maj`; `search.rs`'s trait and
  `impl Gates for GoodOps`; `BitOp`, `BIT_OPS`; `no_truth`. The free `sum3`, `maj` over `Expr` stay (End-state fit).
  The numeric operator arms of church-bv (`machine.rs` `1 2 3 6`, `plan.rs` `0 4 6 7` and `1 | 2 | 3`, `term.rs`'s
  `ops_for` `1 2 3`) all go to constants or the row here.
  church-bv: `term_gb`, `pos_bit` and `Term::bit` each replace their three gate arms by one
  `Node::Op(o, a, b) => match OP_INFO[o].truth { Some(tt) => <the gate, gate_app(tt, ..) for Term::bit>, None => panic!(<the existing text>) }`
  (the `None` arm is today's catch-all panic, which also covers `add` inside a leaf); `Term::add_free`'s `OP_INFO[o].bitwise` read becomes
  `OP_INFO[o].truth.is_some()`; `Machine::step` as in Interfaces;
  the `Machine::nodes` doc comment (ids "add (0), sub (4) and lt (5)", "the bitwise ones (1..=3)", "shl1 (6)") names rows
  with a truth table and the constants instead;
  `witnessed`'s gate arm is `o if OP_INFO[o].truth.is_some()` with memo key `gbit{n}_{tt}`, building
  `(bitwise(n, tt), good_gate_bv(tt, n).0)` (it replaces the three `good2(.., &OP_INFO[k].truth)` lines of
  `plan.rs`'s `1`, `2`, `_` arms); the adder arm's subtractor borrow `g.xor(&x, &ones)` (`machine.rs`, in
  `step`) becomes `g.gate(XOR_TRUTH, &x, &ones)` (`XOR_TRUTH` arrives through `tatic_wasm::encoding::*`);
  `ops_for` (its three `bitwise` calls) is `std::array::from_fn(|o| ..)` with `bitwise(n, tt)` for gate
  rows and a match on `ADD SUB LT SHL1 SHR1` for the rest (its type changes in Task 3). `docs/TOUR.md`: the `encoding/`
  prose names the one gate trait in `tables` and the truth-table builders in `gates` and `good` (words, as that bullet
  has no cites), and a Glossary line "Operator gate row" (inserted in alphabetical order; an `OP_INFO` row with a truth table, from which
  church-bv derives its bit form, circuit, witness, step, sort and join laws; cites
  `crates/church-bv/src/rewrite/term.rs#OP_INFO`, `crates/tatic-wasm/src/encoding/gates.rs#gate_circuit`,
  `crates/tatic-wasm/src/encoding/tables.rs#Gates`). Cite symbols, not line numbers. `PARKED.md`: narrow the "Operators
  as an `enum Op`..." entry to what remains (the id type; `Node` 24 bytes; delete its stale `Machine::last`/`shift_k`
  bare-number claim (`Machine::last` already reads `LT`, `shift_k` is a test helper) and its
  `BIT_OPS`/`good_or_bv`/`GoodOps::new` site list; restate the trigger without "a ninth operator", which is now one
  row); in the "Defined operators inside `Term`..." entry (it says `rewrite_uncached`'s unknown operator "falls into the
  bitwise one" and `Machine::step` "compiles an operator index of 4 or more as a subtractor") fix both claims to the
  row; and add three entries (what, why parked, trigger, evidence, status `parked`): the hand-written `fill_op` zip
  list and the second copy of the adder formulas (Deviations 1, 2), and "bare operator constants in `match` arms and
  `==` tests are not guarded by `op_site_check`" (`plan.rs#witnessed`, `machine.rs#Machine::step`, `machine/lag.rs`,
  `classes.rs`; trigger: a ninth row hits a panic or `unreachable!` arm). Also fix comments the change makes stale (grep each phrase): `term.rs`'s `OpInfo`
  field docs ("bitwise ops only") and the `Node::Op` comment ("`lt` (index 5)"), `search.rs`'s comments naming
  `GoodOps` and `raw_table`, and `docs/TOUR.md`'s `tables` line ("truth-table and BDD builders").
- [ ] **Step 4: Run to see them pass.** `cargo test -p tatic-wasm --lib`, then `cargo test -p church-bv --lib` (run
  (wrapper), `-Name rows1-t2`); then `bash scripts/check/all.sh` (it includes `tour_check` and `one_prover_check`).
  Expected: all pass; tatic-wasm's count equal to Task 1's commit (`good_ops_match_plain_gates` added,
  `gate_rows_build_todays_gates` deleted), church-bv's equal to the base's.
- [ ] **Step 5: Commit** the files above by path;
  `git commit -m "rows1 t2: one Gates trait (gate, konst, sum3, maj) beside Gb; the row's truth drives bit form, step, witness and circuit; bitwise flag, BIT_OPS and the closed gate constants deleted"`.

### Task 3: Commutes and associates from `words`; one sort; the rewriter and join laws read them; sizes follow the table

**Files:**
- Modify: `crates/church-bv/src/rewrite/term.rs` (predicates, `Term::sort_root`, `Term::sorted`; `side_bit`, the `<= 8` assert, `ops_for`'s type, the wasm-row test's array, the shape-bits comment "0..8 an operator at the root; 8..61")
- Modify: `crates/church-bv/src/rewrite/plan.rs` (`Compiler.ops`), `crates/church-bv/src/rewrite/values.rs` (line 376's `[Expr; 8]`, `refl_law`)
- Modify: `crates/church-bv/src/job/tests.rs` (`PROCESS_WIDE`: one entry, length 10 to 11)
- Modify: `crates/church-bv/src/search.rs` (`twin_key`), `crates/church-bv/src/held_lt.rs` (`class_test`, its `[ADD, AND, OR, XOR].contains` at line 74 and its `sorted`)
- Modify: `crates/church-bv/src/rewrite/rewriter.rs` (`rewrite_uncached`, `abstract_atoms`)
- Modify: `crates/church-bv/src/rewrite/join.rs` (`join_eqs`)
- Test: `crates/church-bv/src/rewrite/tests/term.rs`

**Interfaces:**
- Produces, in `term.rs`:
  `fn props(w: &Words) -> (bool, bool)` (commutes, associates; exhaustive over every `x, y, z` below 8 at width 3,
  comparing `w128` results masked to 3 bits);
  `pub fn commutes(o: usize) -> bool`, `pub fn associates(o: usize) -> bool` (`OP_PROPS[o].0` and `.1`, each row's pair
  computed once into a `static OP_PROPS: std::sync::LazyLock<[(bool, bool); OP_INFO.len()]>`, because both are called
  per node in `rewrite_uncached` and `sort_root`; declare it on one line starting `static` or `pub static`, which is
  all `job/tests.rs#declared` parses; `hidden_state_is_classified` flags a `LazyLock` static, so
  `PROCESS_WIDE` gains `("rewrite/term.rs", "OP_PROPS", "commutes and associates per operator, computed once from OP_INFO, pure")`
  and its length becomes 11);
  `impl Term { pub fn sort_root(self) -> Term; pub fn sorted(self) -> Term }` (swap a node's children when
  `commutes(o) && y < x`; `sorted` is `map_children(Term::sorted)` then `sort_root`).
- Sizes: `side_bit` is `1 << (OP_INFO.len() + ((o * 2 + side) * CLASSES + c) % (61 - OP_INFO.len()))` (`CLASSES` is
  already `OP_INFO.len() + 3`), with `const _: () = assert!(OP_INFO.len() < 61, ..)` in place of the deleted `<= 8`
  cap; at 8 rows the same bits as today, so the gate's work counts are expected unchanged (the spec allowed them to
  move). `ops_for`, `Compiler.ops` and `refl_law` use `[Expr; OP_INFO.len()]`. `fill_op`'s zip list is untouched
  (Deviation 1). No new test: `shapes_hold_every_bit_a_matching_pattern_needs` and `term_interning` run at the real
  layout and fail on a bad one.

- [ ] **Step 1: Write the failing tests** in `rewrite/tests/term.rs`:

```rust
#[test]
fn commutes_and_associates_are_read_from_words() {
    let both: Vec<_> = (0..OP_INFO.len()).filter(|&o| commutes(o) && associates(o)).collect();
    assert_eq!(both, [ADD, AND, OR, XOR]);
    let andn = Words { w8: |x, y, _| x & !y, w128: |x, y, _| x & !y }; // truth 0b0100: neither
    assert_eq!(props(&andn), (false, false));
    let first = Words { w8: |x, _, _| x, w128: |x, _, _| x }; // associates, does not commute
    assert_eq!(props(&first), (false, true));
}

#[test]
fn one_sort_orders_commuting_children_only() {
    tatic_kernel::scoped(|| {
        let (x, y) = (Term::v(0), Term::v(1));
        for o in 0..OP_INFO.len() {
            let t = Term::op(o, y, x);
            assert_eq!(t.sort_root() == Term::op(o, x, y), commutes(o), "{}", OP_INFO[o].name);
        }
        let deep = Term::op(SUB, Term::op(XOR, y, x), Term::op(ADD, y, x));
        assert!(deep.sorted() == Term::op(SUB, Term::op(XOR, x, y), Term::op(ADD, x, y)));
        assert!(deep.sort_root() == deep);
    })
}
```

  (`Words`' fields are `fn(x, y, mask)` pointers, so non-capturing closures coerce; `words!` is private to `term.rs`.)
  No test transcribes `join_eqs`'s old body: its order is pinned by the first test (gate rows that both commute and
  associate are exactly `AND OR XOR` after `ADD`) and by the counted gate's work counts.
- [ ] **Step 2: Run to see them fail.** `cargo test -p church-bv --lib -- commutes_and one_sort` (run (wrapper),
  `-Name rows1-t3-red`). Expected: compile error (`commutes` not found).
- [ ] **Step 3: Implement.** `twin_key` uses `sorted` and `sort_root` (its local sort helpers deleted); `class_test` uses
  `Term::sorted` (its `fn sorted` deleted); `rewrite_uncached` returns early on `OP_INFO[o].truth.is_none()` (was
  `matches!(o, SUB | LT | SHL1 | SHR1)`, inside the same `o != ADD` branch) and swaps on `before && commutes(o)`;
  `abstract_atoms`'s arms run `Node::Zero | Node::Ones`, then `Node::Op(o, a, b) if OP_INFO[o].truth.is_some()` (the
  gate arm), then `Node::V(_) | Node::Op(..)` as the one shared atom body; `join_eqs` keeps add's `Assoc` and `Comm`, then
  for each gate row in id order offers the `Bitwise` assoc law if `associates(o)` and the comm law if `commutes(o)`,
  in today's order. Then the sizes: delete `const _: () = assert!(OP_INFO.len() <= 8, ...)` and every `[Expr; 8]` (grep
  `\[Expr; 8\]` in `crates/church-bv`: expect `term.rs`, `plan.rs`, `values.rs` and nothing else); the wasm-row test's
  `rows` array becomes `[_; OP_INFO.len()]`. `Node` stays 32 bytes (`term_interning` asserts it).
- [ ] **Step 4: Run to see them pass.** `cargo test -p church-bv --lib` (run (wrapper), `-Name rows1-t3`). Expected:
  all pass (count +2 over Task 2's commit), including `twin_keys_rename_normalize_below_roots_and_keep_them`, the `held_lt` class test, `hidden_state_is_classified` and `shapes_hold_every_bit_a_matching_pattern_needs`.
- [ ] **Step 5: Commit** the files above by path; `git commit -m "rows1 t3: commutes and associates from words; one commutative sort; rewriter and join_eqs read them; [Expr; OP_INFO.len()] and the shape layout from the table"`.

### Task 4: The guard `op_site_check.sh`

**Files:**
- Create: `scripts/check/op_site_check.sh`, `scripts/check/op_site_check_check.sh`, `scripts/check/op_site_allowlist.txt`
- Modify: `CLAUDE.md` (one line, after the `catch_unwind_check.sh` line)

**Interfaces:**
- `bash scripts/check/op_site_check.sh [root]`: reads the operator names from `crates/church-bv/src/rewrite/term.rs`'s
  `pub const NAME: usize = N;` lines; for each tracked `.rs` under `crates/church-bv/` (the names are church-bv's; the
  other crates have their own `Node` and ops) that is not test code (`lib.sh`'s
  `not_test_code`, plus `#[cfg(test)]` items: skip a file's lines from a column-0 `#[cfg(test)]` or `#[test]` attribute
  through the attributed item, which ends where its `{` braces balance, or at a `;` met at bracket depth 0 (`()`,
  `[]`, `<>`) before any `{` (a column-0 `type X = ..;`, `const`, `use` or `mod x;` has no body; a `;` inside `[u8; 2]`
  is not depth 0); an indented attribute, as on `term.rs`'s `#[cfg(test)] pub fn interp` inside `impl Term`, is not
  skipped, or the rest of the impl would be. `lib.rs`'s `#[cfg(test)] mod corpus;` and `mod encoding_scaling;` files
  are not skipped by name: neither holds an operator name today, which seeding confirms), counts operator names inside a pattern
  `Node::Op(<...>,` (each name in an `|`-list counts, including `Node::Op(o @ (SHL1 | SHR1), ..)`), a `matches!(<expr>, <...>)`
  test and a `[<...>].contains(&` list test; a name is counted once per source position, so
  `matches!(*t.node(), Node::Op(LT, ..))` is one. Everything else is not counted (the cases of Step 1 list the forms). Fails
  (exit 1, naming file and count) when a file's count exceeds its allowlist entry or it has no entry, when a listed
  file's count is below its entry (lower the entry: the list only shrinks) or zero, and on any `OP_INFO[<digit>`,
  `Node::Op(<digit>` or `Node::Op(<ident> @ <digit>` anywhere in those files. It reads CRLF and LF alike.
- `op_site_allowlist.txt`: `# comment` lines, then `<count> <path>` rows, seeded from the failures of a run with an
  empty allowlist, after Task 3.

- [ ] **Step 1: Write the failing test** `op_site_check_check.sh` on `lib.sh`'s `repo op_site_check.sh`, with a
  minimal `crates/church-bv/src/rewrite/term.rs` (the fixture `git add`s its files, as `repo` inits git, and writes
  its allowlist under the fixture root) holding `pub const ADD: usize = 0;` and `pub const XOR: usize = 3;`
  and cases (each `want <case> <rc> <grep text>`): clean file passes (0, `ok`); `Node::Op(ADD | XOR, ..)` unlisted
  (1, a message naming the file); the same file listed at 2 (0); listed at 3 (1, `lower`); `Node::Op(o @ (ADD | XOR), ..)`
  counts 2; `matches!(x, Node::Op(ADD, ..))` counts 1; `o != ADD` and `ADD | XOR => ..` do not count (0);
  `[ADD, XOR].contains(&o)` counts 2; `Term::op(XOR, a, b)` does not count (0);
  `const OPS: [usize; 2] = [ADD, XOR];` does not count (0); `OP_INFO[3]` fails (1); `Node::Op(o @ 1..=3, ..)` fails
  (1); a hit inside `#[cfg(test)] mod tests { }` or a column-0 `#[cfg(test)] fn` whose body has `;` lines before the hit does not count (0); a one-line `#[cfg(test)] fn f() {}` followed by a counted hit in a non-test fn counts (1); a hit inside `#[cfg(test)] fn f(x: [u8; 2]) { .. }` does not count (0); a hit in `foo/tests.rs` or in a file under `crates/other/` does not count (0); an indented `#[cfg(test)]` method followed by a counted hit still
  counts (1); a column-0 `#[cfg(test)] type X = ..;` and `#[cfg(test)] const C: usize = 1;` each followed by a counted
  hit in a non-test fn still count (1 each). The helper writes every fixture with CRLF on a second pass (same results).
- [ ] **Step 2: Run** `bash scripts/check/op_site_check_check.sh`. Expected: fails (guard missing).
- [ ] **Step 3: Implement** `op_site_check.sh` (bash with a perl counter, as `path_cite_check.pl` is used), then seed
  `op_site_allowlist.txt` from the counts an empty-allowlist run prints. Read the seeded rows: every row is a
  site stage 1 left on purpose (expected: every non-gate site, e.g. in `rewriter.rs`, `rules.rs`, `plan.rs`,
  `laws.rs`, `classes.rs`, `streams.rs`, `lag.rs`; `held_lt.rs`'s remaining hits are all inside `#[cfg(test)]` items, so
  it gets no row; the seed is whatever the run prints). A row whose hit names `AND`, `OR` or `XOR` means a site Tasks 2
  and 3 missed: fix it first.
- [ ] **Step 4: Run** `bash scripts/check/op_site_check_check.sh` and `bash scripts/check/all.sh`. Expected: both pass
  (`all.sh` finds the new guard and its test).
- [ ] **Step 5: Add the `CLAUDE.md` line:** "`bash scripts/check/op_site_check.sh` fails on an operator constant of
  church-bv (`rewrite/term.rs`) in a pattern or a list test in a tracked `crates/church-bv/` `.rs` file outside test
  code beyond `scripts/check/op_site_allowlist.txt`'s count for the file (the list only shrinks), and on a numeric
  operator id (`OP_INFO[<digit>`, `Node::Op(<digit>`): a new gate is one row of `OP_INFO` for the sites it counts; construction lists
  (`classes.rs#OPS`, the stream lists), bare constants in `match` arms and `==` tests are not counted (PARKED.md)
  (`op_site_check_check.sh` tests it)."
- [ ] **Step 6: Commit.** `git add scripts/check/op_site_check.sh scripts/check/op_site_check_check.sh scripts/check/op_site_allowlist.txt CLAUDE.md`;
  `git commit -m "rows1 t4: op_site_check, operator sites per file only shrink"`.

### Task 5: Final checks and the counted gate

**Files:** none changed except, at the end, this plan's front matter.

- [ ] **Step 1: The integration tests** (the per-task runs were `--lib`): run (wrapper), `-Name rows1-suite`,
  `-Command "cargo test -j 10 -p tatic-wasm -p church-bv --tests"`. Expected: exit 0, headline "cargo test: N passed, 0
  failed". Then `bash scripts/check/all.sh --tests` (the guards' own tests, the one command not yet run).
- [ ] **Step 2: Build A and B.** First `git worktree list` and `Get-Process` (no orphan run of this plan, no other
  cargo on these target dirs) and `(Get-PSDrive C).Free/1GB` (under 5 GB: stop and report). Each build is
  `cargo build --profile sweep -j 10 -p church-bv` through the wrapper (`-Kind probe`, `-MaxMemGB 20`; check
  `peak_commit_mb` after; a fat-LTO build of several minutes). Before building A, check
  `%LOCALAPPDATA%/claude-runs/tatic` for a saved `church-bv.exe` of the base commit and reuse it. A: the base commit in
  a throwaway `git worktree add --detach "$LOCALAPPDATA/cargo-targets/tatic-rows1-a-src" <base>`, with
  `CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-rows1-a"`; B: HEAD with `.../tatic-rows1-b`. Copy each
  `<target dir>/sweep/church-bv.exe` to `$LOCALAPPDATA/claude-runs/tatic/rows1-exes/A.exe` and `.../B.exe`, and A again as `.../A2.exe` (explicit
  paths, no brace expansion); record both commits and sha256. Delete both target dirs and the worktree when
  the plan lands.
- [ ] **Step 3: The counted gate**, untimed, salts 1 to 3, from this worktree (`tools/runs/target/release/runs.exe` is
  built here). The settings are those of the newest recorded counted gates (`docs/runs/2026-12-06/scripts/ltrecount.sh`:
  `JOBS=1 ARM_MB=12288 ARM_CACHE=...`; `m1gates.sh`: `JOBS=2 ARM_MB=12288`); `streams_ab.sh`'s default `ARM_MB` of 8192
  is below a size-11 class table's need. Check free RAM first (`FreePhysicalMemory`): `JOBS=2` of 12 GB arms needs the
  wrapper's cap above 24 GB, otherwise use `JOBS=1`. Before launching, state the expected duration, taken from the
  newest counted-gate row in `docs/runs.md` with the same salts and `JOBS` (not known at planning), then:
  `docs/runs/2026-12-06/scripts/m1gates.sh` as it is (it runs an A/A of `A.exe` against `A2.exe`, then A against B,
  `JOBS=2`; its header says it is reused): `run.ps1 -Kind gate -Name rows1-gate-ab -Affinity CFF -MaxMemGB 26 -Detach -Command "bash docs/runs/2026-12-06/scripts/m1gates.sh <8.3 exes dir> 1 2 3"`,
  the dir passed as `$(cygpath -d "$LOCALAPPDATA/claude-runs/tatic/rows1-exes")` (a path with a space splits inside
  `-Command`). If free RAM allows only `JOBS=1`, commit a copy of the script with `JOBS=1` under
  `docs/runs/2026-12-07/scripts/` (header comment in its first four lines) and run that instead. Watch `run.json`'s `end`
  (a Bash `run_in_background` `until` loop with a deadline). Expected:
  `streams_ab: rules same in 9 of 9 loops; 0 of 6 arms failed`, equal M and held-out M per band. Work counts per salt
  are reported A against B; equal is expected (Task 3 keeps the layout at 8 rows), a difference in `match` or `walk`
  only is the new baseline the spec foresaw, any other difference is a failure. Rules differing: stop, report the first
  differing loop and its rules diff, do not mark the plan done.
- [ ] **Step 4: The memo-lookup cost.** The counted gate does not see the two `gen_memo` lookups per gate that
  `GoodOps::gate` now costs (x1 accepts them; before, one lookup plus a field). Measure it, no lease:
  `samply/icount.ps1 -Exe` on a machine-proof test exe (`cargo test -p church-bv --lib --no-run`, then the exe with
  `-ExeArgs tree_proof_terms_are_pinned`), A (base) against B, `-Runs 3`, `-Cpu 4`; report the ratio. If it is more than
  noise, park "cache the gate witness in `GoodOps`" in `PARKED.md` with that trigger, in this commit.
- [ ] **Step 5: Record.** This plan `status: done`; commit the plan, `docs/runs.md` (check `git diff -- docs/runs.md`
  first: this worktree's rows are all `rows1-*`; otherwise commit only those by a filtered patch and
  `git apply --cached`) and any `docs/runs/2026-12-07/scripts/` copy, by path, then run `bash scripts/check/all.sh`
  (it now covers the tracked script). Leftovers go to `PARKED.md` first. Docs check: grep `PARKED.md`, `ROADMAP.md`,
  `docs/TOUR.md`, `CLAUDE.md` and `README.md` (dated `docs/tier-cycle/` findings stay as written) for `bitwise`,
  `GoodOps`, `gops`, `OP_INFO`, `BIT_OPS`, "index of 4 or more" and "ninth operator", fix stale wording or "held for"
  lines, and list what was fixed or found stale. The closing report carries the run id, rules 9 of 9, the work counts
  and the instruction-count ratio.

## Outcome (2026-12-07)

Done in commits 12e3ebe8 (t1), d42b9c89 (t2), f198ba58 (t3), f5274127 and a5cf3524 (t4), c0bb08b3 (review fixes).
Deviations 1 to 4 stood as written (the user's go, b1, named none).

- Task 1, the falsifier: `gate_circuit` and `gate_witness` were node-equal to `and_`, `or_`, `xor_` and to `good2`'s
  proofs, and the word-wide forms equal at widths 1 to 8, before the old side was deleted; all 16 truth tables build a
  gate that computes its table and a witness the kernel checks (`every_truth_table_builds_a_checked_gate`, kept).
- Suites: base 213 (church-bv) and 74 (tatic-wasm) `--lib` tests (run `2026-12-07-rows1-base`); at the end 215 and
  76, and 294 with the integration tests (run `2026-12-07-rows1-suite`); `tree_proof_terms_are_pinned` unchanged.
- The counted gate (run `2026-12-07-rows1-gate-ab`, salts 1 to 3, `JOBS=2`, memory cap 16 GB, peak 8.5 GB; rows in
  `docs/runs/2026-12-07/rows1-gate.txt`): A is 79d389f8, B is a5cf3524. Rules same in 9 of 9 loops in the A/A and in
  the A/B; M 341 and held-out 3573 in every arm; `walk` 191,323,045 in every arm; `match` and `op` differ between A
  and B by at most 9 ppm in a salt, the order of A against its copy (5 ppm). So the layout at 8 rows is unchanged and the gate is
  "same". B predates c0bb08b3, which replaces operator numbers by their constants in `build_fixed_rules` and changes
  no value.
- The memo-lookup cost (Task 5 Step 4): `tree_proof_terms_are_pinned` under `icount.ps1`, 12 runs each on CPU 4:
  A best 930.2 M, median 934.8 M instructions; B best 931.6 M, median 933.9 M; spread 0.2 to 0.5% of best. No
  difference beyond the spread, so nothing is parked for it.
- The final review (one reviewer, the whole range) found no behaviour change and one leftover, fixed in c0bb08b3:
  `rewrite/rules.rs#build_fixed_rules` built the fixed rules with bare operator numbers, which the guard did not see;
  the guard now fails on `op(<digit>` too. The operator numbers in five test files (184 of them) were named on
  2026-12-07 (c3), and the guard's numeric rule now reads test code too.

Rulings made while executing: the counter is its own file, `scripts/check/op_site_count.pl`; it tracks `()` and `[]`
only when finding a test item's end (a `<<` would unbalance `<>`, and a `;` inside `<..>` is inside `[..]`); it blanks
line comments and plain literals before counting; the `PARKED.md` entry on unguarded bare constants landed with the
guard it cites (t4), not in t2; Task 2's tests and code were changed in one step (its red state was the compile
errors of Task 1's names); the gate ran at the 16 GB cap the earlier counted gates used, not 26 GB (free memory was
21 GB; the peak was 8.5 GB).
