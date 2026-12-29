---
status: draft
---

# A sealed row in `Ins`: the language holds what a guard approximates

Item AT3 of `docs/superpowers/plans/2026-12-29-cleanup.md`. Direction chosen by the user: the language enforces what
`scripts/check/ins_row_check.sh` approximates, and that guard goes. This is a design, not a plan.

## What there is today (read 2026-12-29)

- `crates/tatic-wasm/src/machine.rs#Ins` has the struct variant `Row { name: &'static str, operand: i64 }`, derived
  `Clone, Debug, PartialEq, Eq`. Five constructors (`Ins::at`, `row`, `get`, `set`, `konst`) are the one home; they
  check nothing, so privacy only completes "one home for construction", where the guard cannot see `Self::Row {`, a
  `use` alias or a macro body.
- Sites, by `grep -rno "Ins::Row {" --include=*.rs crates | awk -F: '{print $1}' | sort | uniq -c`: tatic-wasm
  production 6 lines (the constructor and 5 readers: `Entry::locals`, the closure in `shape_check`, `shape`,
  `prog.rs#seq_step`, `print.rs#print_body`), 5 literals in one `machine.rs` test, 28 in `crates/tatic` (all patterns
  or constructor calls' arguments, none a literal row), none in any other crate.

## Design

Searched: tried removing the name string (`Ins::at` has no `Table`, and unknown-name rows, which `shape_check` and its
tests decline, would become unrepresentable), the new module (needed: private items are visible to child modules, so a
type in `machine.rs` is open to `prog.rs`), the constructors (257 call lines, `grep -rnE
'Ins::(at|row|get|set|konst)\(' crates | wc -l`), a new payload type and reader (replaced by a token, below) and
`#[non_exhaustive]` (stops at the crate edge: a literal inside tatic-wasm still compiles). Removed the payload type and
its reader. No option beyond the token survived that is not prior art.

`Ins::Row { name, operand, seal: Seal }`, with `pub struct Seal(());` in a new private `mod ins;`
(`crates/tatic-wasm/src/machine/ins.rs`), deriving what `Ins` derives. The field of `Seal` is private to `ins.rs`, so
only code there can build a row, and `machine.rs` and `prog.rs` cannot. `ins.rs` holds `Seal` and the five constructors
(an inherent `impl Ins` may sit in any module of the crate). `Ins` stays in `machine.rs`. A pattern that ends in `..`
compiles everywhere; one that lists `name, operand` alone gets `, ..` appended. Slice patterns, match arms and
`matches!` keep their shape and their string-literal names; the exhaustive matches stay exhaustive. Derived `Debug`
still contains `name: "<row>"`, which `holds_row` in `gate_mutants.rs` searches for. The five test literals become
`matches!(Ins::at("load", 8), Ins::Row { name: "load", operand: 8, .. })`. That a literal cannot be built outside
`ins.rs` is inferred from the privacy rules; a throwaway compile confirms it.

## End-state fit

- Target: `Seal` and the five constructors in `crates/tatic-wasm/src/machine/ins.rs`; the `, ..` edits at the 6
  production lines and the patterns in `crates/tatic`. `Ins` stays in `machine.rs`, so the cites in `docs/TOUR.md` and
  the tier-cycle section "v0.7's first steps" stay valid; the tour's `machine.rs` bullet names `machine/ins.rs` in the
  same commit.
- Deletes: `scripts/check/ins_row_check.sh`, `ins_row_sites.pl` and `ins_row_check_check.sh` (81 lines over the three,
  `wc -l`), the `CLAUDE.md` bullet, the comment above `impl Ins` and the TOUR sentence naming `Ins::Row { name, operand
  }` (now with `seal`). Cites of the deleted paths under `docs/superpowers/` stay as history; the cleanup plan's AT3
  text (stale counts, and it reopens H1 of the 2026-12-12 plan) is corrected when this lands.
- Guard: the compiler. `frame_slot_check.sh` and its fixtures are untouched (it matches the string pair on one line,
  not the `Ins::Row {` spelling); run it after the rewrite as a check.
