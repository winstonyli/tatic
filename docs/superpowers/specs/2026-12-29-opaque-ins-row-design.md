---
status: done
---

# An opaque row in `Ins`: the language holds what a guard approximates

Item AT3 of `docs/superpowers/plans/2026-12-29-cleanup.md`. Direction chosen by the user: the language enforces what
`scripts/check/ins_row_check.sh` approximates, and that guard goes. This is a design, not a plan.

## What there is today (read 2026-12-29)

- `crates/tatic-wasm/src/machine.rs#Ins` has the struct variant `Row { name: &'static str, operand: i64 }`, derived
  `Clone, Debug, PartialEq, Eq`. Five constructors (`Ins::at`, `row`, `get`, `set`, `konst`) are the one home; they
  check nothing, so privacy only completes "one home for construction", where the guard cannot see `Self::Row {`, a
  `use` alias or a macro body.
- Sites, by `grep -rno "Ins::Row {" --include=*.rs crates | awk -F: '{print $1}' | sort | uniq -c`: 37 lines. In
  tatic-wasm 11: the constructor, 3 readers in `machine.rs` (`Entry::locals`, the closure in `shape_check`, `shape`),
  `prog.rs#seq_step`, `print.rs#print_body`, and 5 literals in one `machine.rs` test. In `crates/tatic` 26, all
  patterns (none builds a row). None in another crate.

## Design

Searched: tried a token `seal: Seal`, `#[non_exhaustive]` on the variant, and a non-`Clone` seal with a hand-written
`Clone for Ins` (all fail, below); dropping the name string (unknown-name rows, which `shape_check` declines, would
become unrepresentable). Removed the token. A smart constructor over private fields survived; no novel option did.

Rejected, the token `Ins::Row { name, operand, seal }`. An enum variant's fields are public, so a seal is a value
anyone can take out of one row and put into another: `let Ins::Row { seal, .. } = Ins::row("nop"); Ins::Row { name:
"bogus", operand: 1, seal }` compiled under `rustc --edition 2021 --crate-type lib` with a `Clone` seal, with a
non-`Clone` seal moved out of an owned row, and with `#[non_exhaustive]` (it binds only across crates).

Chosen, a newtype: `Ins::Row(RowIns)`, `pub struct RowIns { name: &'static str, operand: i64 }` in a new private
`mod ins;` (`crates/tatic-wasm/src/machine/ins.rs`; not `Row`, the table's type), deriving what `Ins` derives. `ins.rs`
holds `RowIns`, its readers `name()`, `operand()` and `parts() -> (&'static str, i64)`, and the five constructors (an
inherent `impl Ins` may sit in any module of the crate); `Ins` stays in `machine.rs`. Checked with rustc: outside
`ins.rs`, `RowIns { name: "x", operand: 1 }` and `RowIns { name: "x", ..old }` fail with E0451 "fields `name` and
`operand` of struct `Row` are private", and `r.name = "x"` with E0616; moving or cloning an existing row into
`Ins::Row(r)` compiles. The 31 pattern lines (37 above, less the constructor and the 5 test literals) become:

- 17 with a literal name (13 `matches!`, 2 of them slice patterns, and arms and `if let`): `Ins::Row(r) if r.name() ==
  "const"`, then `r.operand()`, or `r.parts() == ("store", 8)`; a slice pattern takes one binding per element and a
  guard on all.
- 14 that bind (9 in `crates/tatic`, 3 more in `machine.rs`, `prog.rs`, `print.rs`): `Ins::Row(r)`, then `let (name,
  operand) = r.parts();`; a `{ .. }` or `row @` pattern becomes `Ins::Row(_)`. Exhaustive matches stay exhaustive.
- The 5 test literals have nothing to compare with; they become `parts()` of the built row, in a test inside `ins.rs`.
- Derived `Debug` still prints `name: "<row>"`, which `holds_row` in `gate_mutants.rs` searches for.

Holes left: a row moved or cloned out of an `Ins` is a row (harmless: the constructors made it); `ins.rs` can build
anything, so it stays small; constructors still check nothing, so a bad name is possible by design.

## Decide (keep the guard)

Searched: nothing removed. 31 site rewrites for what the guard mostly catches make it a serious rival.

- Newtype (recommended): Pro: the compiler enforces it, no spelling to evade; three guard files and a bullet go; Con:
  31 lines change by hand.
- Keep `ins_row_check.sh`: Pro: no site changes; Con: it misses `Self::Row {`, aliases and macro bodies.

## End-state fit

- Target: `RowIns`, readers and constructors in `crates/tatic-wasm/src/machine/ins.rs`; the 31 rewrites. `Ins` stays in
  `machine.rs`, so the cites in `docs/TOUR.md` and the tier-cycle section "v0.7's first steps" stay valid; the tour's
  `machine.rs` bullet names `machine/ins.rs`, and its "emits `Ins::Row { name, operand }`" becomes `Ins::Row(RowIns)`,
  in the same commit.
- Deletes: `scripts/check/ins_row_check.sh`, `ins_row_sites.pl` and `ins_row_check_check.sh` (81 lines, `wc -l`), the
  `CLAUDE.md` bullet and the comment above `impl Ins`. Cites of the deleted paths under `docs/superpowers/` stay as
  history; the cleanup plan's AT3 text (stale counts, reopens H1 of the 2026-12-12 plan) is corrected when this lands.
- Guard: the compiler. `frame_slot_check.sh` is untouched and still means something: it matches the string pair in an
  or-pattern on one line, which `("local.get" | "local.set", n)` over `parts()` and `matches!(r.name(), "local.get" |
  "local.set")` still are; `r.name() == "local.get" || r.name() == "local.set"` is not, and never was.

## Outcome (2026-12-29)

Built as designed: `RowIns` and the five constructors are in `crates/tatic-wasm/src/machine/ins.rs`, `Ins::Row(RowIns)`
in `machine.rs` (`mod ins;` plus a private `use ins::RowIns;`, no new `pub` item: the type is unnameable outside the
crate, and every reader goes through `name()`, `operand()` and `parts()`); the three guard files, the `CLAUDE.md`
bullet and the `impl Ins` comment are deleted. The 31 pattern lines became 5 in tatic-wasm (`Ins::Row(r)`, then `let
(name, operand) = r.parts();`) and 26 in `crates/tatic`: 14 `Ins::Row(r) if r.name() == X` in a `matches!`, an arm or a
slice pattern, 2 `if let Ins::Row(r) = i && r.name() == X` (edition 2024's let chain, which the design did not name), 4
`r.parts() == (name, operand)`, and 6 that bind and read (`let Ins::Row(r) = .. else`, `out.push(r.parts())`, an
operand-only guard, `Ins::Row(r)` over `r.name()`, `Ins::Row(_)`). No match gained a wildcard arm. The five test
literals became `ins_constructors_build_the_literal_rows` inside `ins.rs`, comparing `parts()`; the test counts are
unchanged (tatic-wasm 77, tatic lib 444). Privacy was checked by compile: with `fn f() -> RowIns { RowIns { name: "x",
operand: 1 } }` added to `machine/prog.rs`, `cargo check -p tatic-wasm` (run `2026-12-29-at3-must-fail`) failed with
`error[E0451]: fields `name` and `operand` of struct `ins::RowIns` are private`; the line was then removed.
