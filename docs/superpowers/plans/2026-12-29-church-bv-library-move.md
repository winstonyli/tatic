---
status: done
---
# Move church-bv's proof library out of tatic-wasm's `encoding`

**Goal:** the 40 items of `crates/tatic-wasm/src/encoding/` that only church-bv uses, and 2 test-only builders, move
into church-bv: `crates/church-bv/src/library.rs` and `library/tests.rs` (which also takes the scaling tests of
`encoding_scaling.rs`), where `#![deny(dead_code)]` in `crates/church-bv/src/lib.rs` checks them from then on. No item
changes its name, signature or body.

**Spec:** `docs/superpowers/specs/2026-12-29-church-bv-encoding-home-design.md` (the user chose "Move to church-bv"),
which holds the design. This plan departs from it once: `encoding_scaling.rs` folds into `library/tests.rs` (its reason
to exist, a `Job` and `Setup` that tatic-wasm's tests could not reach, is gone), so `tests` needs no `pub(crate)`.

## Global constraints

- Baseline: HEAD c7cc14cb, tree clean, `bash scripts/check/all.sh` prints `all: ok`. It must again after Task 2, and
  `bash scripts/check/tour_check.sh` must print `0 broken`.
- Do not reflow moved lines (several are over 119 columns today). `$S` below is the session scratchpad
  `C:\Users\WINSTO~1\AppData\Local\Temp\claude\s\313291975619\scratchpad`.
- Cargo through the run wrapper, with `-j 6`, in this worktree's target dir (the one rows `2026-12-29-at3-*` of
  `docs/runs.md` used):

  ```
  powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name <name> -Affinity CFF \
    -Command 'set "CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-v17" && <cargo command>'
  ```

  Output lands in `%LOCALAPPDATA%\claude-runs\tatic\<date>-<name>\` (`out.log`, `err.log`, `run.json`). After an
  edit, check `err.log` shows `Compiling <crate>` before trusting a result.
- No compatibility re-exports, aliases or shims: the old paths vanish and every caller is fixed once.

## End-state fit

Why it can live there: church-bv depends on tatic-wasm and tatic does not depend on church-bv, and `deny(dead_code)`
flags an unused item in church-bv, never a `pub` item of the library crate tatic-wasm.

- `crates/church-bv/src/library.rs` (new): the 40 items. Replaces and deletes
  `crates/tatic-wasm/src/encoding/{good,tables,proofs}.rs`.
- `crates/church-bv/src/library/tests.rs` (new): the 2 builders, 13 tests and scaling section. Replaces and deletes
  the 13 tests of `encoding/tests.rs` and `crates/church-bv/src/encoding_scaling.rs` with its `mod` line.
- `crates/tatic-wasm/src/encoding/cx.rs` and `gates.rs`: take the staying items of `good.rs` and `proofs.rs`.
- Reach: module lines, tatic-wasm's `hashbrown` (only `tables.rs` used it), `job/tests.rs#hidden_state_is_classified`,
  tatic-wasm's `lib.rs` `//!` line, `docs/TOUR.md`, `PARKED.md`, the cleanup plan's AC1 paragraph, the spec.

The rule "tatic-wasm's `encoding` holds what its machine needs; the proof library is church-bv's" gets one sentence in
`docs/TOUR.md`; no guard can see the reverse drift, as the spec's End-state fit says.

## What moves (verified 2026-12-29)

42 items move. Each moves with every line from its doc comment to its closing brace, unchanged.

To `library.rs` (40):

- from `good.rs` (17, all but `holds`, `ck`, `checked`): `good_bool`, `bit_lemma`, `eta_bit`, `eta_lemma`,
  `church_tuple`, `good_bv_step`, `good_bv`, `good_bit`, `good2`, `gate_witness`, `good_add`, `good_sub`,
  `good_ripple`, type `BitPair`, type `Bits4`, `good_vec`, `good_lt_word`; with its three `// ----` section
  comments (the universal lemma; the `GoodBool` of a literal bit; `GoodBv` preserved by the gates and by `add`, `sub`
  and `lt_word`).
- from `tables.rs` (16, all): `lemma_n`, type `Cut`, `lemma_tree`, `lemma_n_ty`, struct `TabBdd` (fields `nodes`,
  `root`), `tab_bdd`, `table_body` (with its `thread_local!` `BODIES`), `table_expr`, `sum3`, `maj`, `assoc_table`,
  `assoc_side`, `assoc_g`, struct `Gb` (fields `e`, `g`, `#[derive(Clone)]`), trait `Gates` (type `S`, `gate`,
  `konst`, default `sum3` and `maj`), struct `GoodOps` with its `impl Gates for GoodOps`.
- from `proofs.rs` (4): `comm_lemma`, `add_comm_proof` (with the commutativity section comment), `good_gate_bv`,
  `add_assoc_proof` (with the associativity section comment).
- from `equality.rs` (1): `good_lit`. From `gates.rs` (2): `binders`, `bits_to_bv`.

To `library/tests.rs` (2 builders), from `proofs.rs`: `add_zero_proof`, `add_identity_proof`. Their only users are
moved tests and `encoding_scaling.rs` (also moving there): `git grep -nw add_zero_proof` and
`git grep -nw add_identity_proof`. The `cargo check --workspace --all-targets` of Task 1 runs under `deny(dead_code)`,
so it fails on any item of the 42 with no user; a flagged item is a finding: report it before deciding its fate.

Stay in tatic-wasm, moving within it: `holds`, `ck`, `checked` from `good.rs` to `cx.rs` (after `law`, before the
`ty!` macro); `bitwise`, `or_bv`, `and_bv`, `xor_bv` from `proofs.rs` to `gates.rs` (after `is_ok`, before the
"Circuits over operand bits" section comment), with their section comment cut to "Bitwise word operators" (its "and
their `GoodBv` witnesses" half is `good_gate_bv`, which moves). `gates.rs#lt_s` and the `wasm.rs` rows `or`, `and`,
`xor` use them. No staying item uses a moved item: a staying file that names one fails `cargo check` in Task 1.

Order inside `library.rs`: a `//!` line (church-bv's proof library over tatic-wasm's `encoding`: good witnesses,
case-tree lemmas, truth tables, the gate trait, the laws of `add`; only church-bv calls it, so its dead code is
flagged), `use super::*;`, then the `good.rs` items in file order with `good_lit`, `binders` and `bits_to_bv` after
`good_bv`, then `tables.rs` in file order, then the `proofs.rs` items in file order, then `#[cfg(test)] mod tests;`
as the last line. No child modules besides `tests`. Every moved item keeps its plain `pub` (spec).

### Tests

Move (13), each with the comment lines directly above it, in this order, to `library/tests.rs` after `use super::*;`
and the two builders: `table_bodies_are_shared_per_truth_table`, `add_zero_is_the_identity_on_a_symbolic_good_vector`,
`add_zero_proof_size_scales_gently`, `add_is_commutative_on_symbolic_good_vectors`,
`a_large_check_does_not_churn_stack_segments` (`#[ignore]`), `good_lit_is_a_witness_of_its_literal`,
`lt_witness_checks`, `add_preserves_goodness`, `bv_lemma_scaling_good_add` (`#[ignore]`),
`add_is_associative_on_symbolic_good_vectors`, `lemma_tree_splits_the_lead_first_and_stops_at_a_cut` (its comment
starts `// v1:`), `good_ops_match_plain_gates`, `every_truth_table_builds_a_checked_gate`. Each names a moved item.
After them, the whole of `encoding_scaling.rs` below its `use super::*;` line: `scaling_scoped` and the four ignored
tests `add_zero_lemma_scaling_scoped`, `add_comm_scaling_scoped`, `profile_add_zero`, `add_assoc_scaling_scoped`
(their last path segments are unchanged, so the `lemma_times.sh` filters still match). Its two `//!` lines go: the
file's one-line description is not needed once it is a section of `library/tests.rs`.

Stay in `crates/tatic-wasm/src/encoding/tests.rs` (9, none names a moved item), with the helpers `run` and `rem_ref`
and the "Conjecture miner" comment: `constants_are_built_once_per_generation`,
`constants_are_keyed_by_their_build_function`, `karrow_is_the_arrow_chain`,
`church_bitvector_add_computes_by_conv_at_8_bits`, `eq_bv_computes_on_literals`,
`rem_s_computes_on_literals_n8_sample`, `rem_s_computes_on_literals_n8_exhaustive` (`#[ignore]`),
`rem_s_computes_on_literals_n64_edges_and_random`, `div_s_computes_on_literals_inside_its_domain_n8_sample`.

Counts (rows `2026-12-29-at3-wasm` and `2026-12-29-ac8-churchbv`): 11 passing and 2 ignored tests move. Expected
tatic-wasm 77 passed -> 66, church-bv 221 -> 232; the ignored counts of the lib binaries fall by 2 and rise by 2.
`size_check.sh` and `test_placement_check.sh` (inside `all.sh`) cover the sizes.

## Tasks

### Task 1: The move

1. Create `crates/church-bv/src/library.rs` with the 40 items (order and header as above), and
   `crates/church-bv/src/library/tests.rs` with `use super::*;`, the two builders (with their doc comments, `pub fn`
   kept), the 13 tests and the scaling section. Leave `#[cfg(test)] mod tests;` last in `library.rs`.
2. tatic-wasm: add the trio to `cx.rs` and extend its `//!` line to name the closed check (`holds`) and its panicking
   forms; add the four to `gates.rs` and delete `binders` and `bits_to_bv` from it; delete `good_lit` from
   `equality.rs`; delete `good.rs`, `tables.rs`, `proofs.rs`; delete the 13 tests from `encoding/tests.rs`; in
   `crates/tatic-wasm/src/encoding.rs` delete `mod good;`, `mod proofs;`, `mod tables;` and their three `pub use`
   lines; delete `hashbrown.workspace = true` from `crates/tatic-wasm/Cargo.toml`; in `crates/tatic-wasm/src/lib.rs`
   change the `//!` phrase "`encoding` holds the words, gates and their proofs" to say it holds the words, gates and
   circuits the machine and rows need, the proof library over them being church-bv's `library`.
3. church-bv: in `crates/church-bv/src/lib.rs` add `mod library;` after `mod lemma_cache;`, and
   `#[allow(unused_imports)]` + `use library::*;` after the `use tatic_wasm::encoding::*;` pair; delete
   `#[cfg(test)] mod encoding_scaling;` (two lines) and the file `crates/church-bv/src/encoding_scaling.rs`.
4. In `crates/church-bv/src/job/tests.rs#hidden_state_is_classified`, change the `BODIES` entry's key from
   `"../tatic-wasm/src/encoding/tables.rs"` to `"library.rs"` (the `CONSTANTS` entry stays). Change the comment
   "the encodings' memos live in tatic-wasm" to say tatic-wasm's memos (`CONSTANTS`, the wasm table) live there.
5. Check run, name `libmove-check`: `cargo check --workspace --all-targets -j 6`. Then two test runs, named
   `libmove-wasm` and `libmove-bv`: `cargo test -p tatic-wasm -j 6` and `cargo test -p church-bv -j 6`.

Check (all must hold):
- `libmove-check` exits 0 and `grep -cE '^(warning|error)' "<run dir>/err.log"` is 0. If it names a `never used`
  item, that is a finding: report it.
- Headlines: tatic-wasm 66 passed, 0 failed (2 binaries); church-bv 232 passed, 0 failed (4 binaries); the lib
  ignored counts are 2 lower and 2 higher than before.
- `ls crates/tatic-wasm/src/encoding/` lists `cx.rs equality.rs gates.rs tests.rs`;
  `git grep -n hashbrown -- crates/tatic-wasm` prints nothing.
- The move changed no moved line. Run:

  ```
  d() { git diff -U0 HEAD -- crates/tatic-wasm/src/encoding.rs crates/tatic-wasm/src/encoding \
          crates/church-bv/src/encoding_scaling.rs | tr -d '\r' | grep -vE '^(---|\+\+\+) (a/|b/|/dev/null)'; }
  d | sed -n 's/^-//p' | sort > "$S/removed.txt"
  { d | sed -n 's/^+//p'; cat crates/church-bv/src/library.rs crates/church-bv/src/library/tests.rs | tr -d '\r'; } |
    sort > "$S/added.txt"
  comm -3 "$S/removed.txt" "$S/added.txt" | grep -v '^\s*$'
  ```

  The residue may hold only module lines, `use` lines, `//!` lines and section-comment lines; anything else is an
  edited moved line: undo the edit or report it. The diff counts lines, not their order, so also read each `// ----`
  header in `library.rs`, `gates.rs` and `cx.rs` and the comment above each moved test (`// v1:` above
  `lemma_tree_splits_the_lead_first_and_stops_at_a_cut` included).

### Task 2: Docs and the reach

1. `docs/TOUR.md`, line "- `encoding/` (parent `encoding.rs` re-exports the pieces): ...": drop `good`, `proofs` and
   `tables`; `cx` also holds the closed check `holds` and its panicking `ck` and `checked`; `gates` also holds the
   bitwise word operators; `equality` is unchanged (`not_` and `mux` stay). End the line with the rule:
   tatic-wasm's `encoding` holds what its machine and rows need; the proof library over good witnesses is
   church-bv's `library`.
2. `docs/TOUR.md`, the church-bv paragraph "The bit-vector library (`crates/church-bv/src/`; ...)": delete its
   `; `encoding_scaling.rs`: the encoding's scaling tests that need a `Setup`` clause; add a first bullet,
   `library.rs`: the proof library: good witnesses (`GoodBool`, `GoodBv`) and their preservation by the gates and by
   `add`, `sub`, `lt_word`; case-tree lemmas (`lemma_n`, `lemma_tree`); truth-table bodies; the gate trait `Gates`
   with `GoodOps`; the commutativity and associativity proofs of `add`; `library/tests.rs` holds its tests, the
   test-only `add x 0 = x` builders, and the scaling tests that need a `Setup`.
3. `docs/TOUR.md` glossary: "Good witness (GoodBool, GoodBv)" cites `crates/church-bv/src/library.rs#good_bv` in
   place of `crates/tatic-wasm/src/encoding/gates.rs#binders`; "Operator gate row" cites
   `crates/church-bv/src/library.rs#Gates` in place of `crates/tatic-wasm/src/encoding/tables.rs#Gates`.
4. `PARKED.md`, "The formalised Wasm target machine's remaining obligations over Church bit-vectors": "D3, D1, D2 and
   `good_add` are built (`crates/tatic-wasm/src/encoding/`)" keeps that cite for D3, D1, D2 and gives `good_add` its
   own, `crates/church-bv/src/library.rs` (whether D1 to D3 are built as the entry says is outside this plan). Add one
   clause to "Why": the proof library lives in church-bv, under its `deny(dead_code)`, since the move (cite the
   spec). Add one clause to "Trigger": a consumer in tatic-wasm or tatic needs the witness layer (see the spec's
   End-state fit).
5. `PARKED.md`, "One copy of the adder formulas": all three sites move, so its location becomes
   `crates/church-bv/src/library.rs`: the `Gates` trait's `sum3` and `maj` defaults and the free `sum3` and `maj`
   beside them, and `good_ripple` and `good_lt_word` in the same file (replace "`tables.rs`" and "`good.rs`'s").
   The rest of the entry is unchanged. (The spec says the entry is "true of only half the formulas after the move";
   reading the three sites shows all of them move.)
6. `PARKED.md`: delete the whole entry "The proof library's home: church-bv's own items of `encoding` still in
   tatic-wasm" (the move is its trigger).
7. `docs/superpowers/plans/2026-12-29-cleanup.md`, the AC1 paragraph: add one sentence at its end saying the move is
   done by `docs/superpowers/plans/2026-12-29-church-bv-library-move.md`. Nothing else of that plan changes.
8. The spec: front matter `status: done`; after its first paragraph add `## Outcome` with the date, a link to this
   plan, any item `libmove-check` flagged and its fate, and the departure from it (the Spec paragraph above: the
   spec's lines saying `tests` is `pub(crate)` are superseded). The session adds the commit id when it commits.
9. After the checks below pass, set this plan's front matter to `status: done`.

The `docs/tier-cycle/` cites of the deleted files need no edit: `path_cite_check.pl` skips a cite whose line or the
line before says "reverted" or similar, which both full-path cites there do (`14-the-kernel/03-...md` line 13,
`06-...md` line 806), and the other hits are not `crates/` paths. They stay as dated history.

Check (all must hold):
- `bash scripts/check/all.sh` prints `all: ok`; `bash scripts/check/tour_check.sh` prints `0 broken`.
- Stale prose: this

  ```
  p='encoding/(good|tables|proofs)\.rs|tatic-wasm/src/encoding/`|encoding::(good|tables|proofs)|(good|tables|proofs)\.rs#|encoding_scaling'
  git grep -nE "$p"'|`(good|tables|proofs)\.rs`' -- . ':!docs/superpowers' ':!docs/runs' ':!docs/runs.md'
  ```

  prints only: `PARKED.md`'s obligations entry (D1 to D3 stay in tatic-wasm), `docs/benchmarks.md` (another, deleted
  `proofs.rs`, a bench), and dated history lines of `docs/tier-cycle/` (the two cites above, `15-.../01-compiled-...`
  line 611, and the prose on `eta_lemma` in `15-.../49-the-class-table-step.md` line 138, which the grep does not
  match). Dated run scripts under
  `docs/runs/` and plans and specs under `docs/superpowers/` are history and stay. Each other hit is fixed.
- `git diff --stat` lists only files this plan names.
- Read each changed sentence of `PARKED.md` and `docs/TOUR.md` against the code: the guards read only backticked
  `crates/...` paths, and `crates/tatic-wasm/src/encoding/` still exists.

## Outcome (2026-12-29)

Done in the working tree, uncommitted. `library.rs` is 634 lines and `library/tests.rs` 344 (the plan estimated 636 and
338); the diff against HEAD is 58 insertions and 1035 deletions over 15 files (the three deleted encoding files, 198 +
316 + 211 lines, and `encoding_scaling.rs`, 63).

- Flagged by `deny(dead_code)`: none. `libmove-check` (`check --workspace --all-targets`) exited 0 with no warning or
  error; a probe `pub fn` added to `library.rs` was flagged "never used" in `libmove-probe` and then removed, so the
  lint does reach the file.
- Test lists (`lib-list-{wasm,cbv}-{before,after}`): tatic-wasm 80 -> 67 listed, church-bv lib 247 -> 260 (13 each way);
  the 13 moved tests and the 4 scaling tests are present under `library::tests::`, none lost, none new.
  Passed: tatic-wasm 77 -> 66 (`lib-wasm`, 1 ignored left), church-bv 221 -> 232 (`lib-cbv`, 28 ignored in the lib, 2
  more), tatic lib 444 passed (`lib-tatic`).
- `git diff Cargo.lock`: only `"hashbrown 0.16.1"` leaves the `tatic-wasm` entry. The moved-line check left only
  module, `use`, `//!` and section-comment lines.
- Notes on the plan: it did not name `Cargo.lock` (changed, as the spec says) or CRLF (the new `.rs` files and the edited
  crates, `PARKED.md` and `TOUR.md` files keep CRLF). The stale-prose grep also prints
  `docs/tier-cycle/11-the-frontier-and-v0-5.md` line 679, dated history that stays. The guards read `git ls-files`, so
  `all.sh` only passes with the new files in an index: it printed `all: ok` against a throwaway copy of the index
  (`GIT_INDEX_FILE`) with `git add -A`; the real index is untouched, and the committing session must stage and rerun it.
