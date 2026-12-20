//! S4 (v0.8): a toy second instruction table through the unchanged gate. Both the source reading and the machine read
//! the table given, so accepting a `sub` that no wasm row means (operands swapped, one added) shows the gate reads its
//! argument and not the wasm table.
use crate::jit::compile::{CompiledFragment, Item};
use crate::lang::term::{Hash, TermStore};
use crate::gate::{gate, Verdict};
use crate::support::samples::source;
use tatic_kernel::{app2, lam};
use tatic_wasm::encoding::{add, constant_n, lit, sub};
use tatic_wasm::machine::{Class, Entry, EnvAccess, Ins, Row, Table};
use tatic_wasm::ops::Dom;

/// The wasm `name` row's meaning and line under the toy.
fn as_wasm(name: &'static str) -> Row {
    *tatic_wasm::wasm::table().row(name).unwrap_or_else(|| panic!("no wasm row {name:?}"))
}

/// `const`, `local.get` and `lt` as wasm's; `sub` means `\x y. add (sub y x) 1`.
fn toy() -> Table {
    Table::new(vec![
        as_wasm("const"),
        as_wasm("local.get"),
        Row {
            name: "sub",
            class: Class::Word,
            dom: Dom::TOTAL,
            value: Some(|_, x, y| Some(y.wrapping_sub(x).wrapping_add(1))),
            meaning: |_c, m, _| lam(m.v(), lam(m.v(), app2(constant_n(add, m.n), app2(constant_n(sub, m.n), tatic_kernel::var(0), tatic_kernel::var(1)), lit(m.n, 1)))),
            line: |_| "toy.sub".to_string(),
            frame_slot: false,
        },
        as_wasm("lt"),
    ])
}

/// The one-entry fragment of `h` with `code` as its body.
fn frag(h: Hash, arity: usize, code: Vec<Ins>) -> CompiledFragment {
    CompiledFragment {
        arity,
        module: vec![
            Item::Text(tatic_wasm::print::header_text(false)),
            Item::Func { pos: 0, entry: Entry { width: arity, env: EnvAccess::Direct, code }, source: Some(h) },
            Item::Text(tatic_wasm::print::FOOTER.to_string()),
        ],
        tables: vec![],
        needs_hp_reset: false,
        entry_pos: 0,
    }
}

fn verdict(src: &'static str, code: Vec<Ins>) -> Verdict {
    super::gate::big(move || {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        gate(&toy(), &s, h, &frag(h, 2, code))
    })
}

#[test]
fn the_toy_table_accepts_its_terms() {
    let diff = || vec![Ins::get(0), Ins::get(1), Ins::row("sub")];
    assert_eq!(verdict("(lam (a b) (sub a b))", diff()), Verdict::Accepted);
    let branch = vec![Ins::get(0), Ins::get(1), Ins::row("lt"), Ins::If(diff(), vec![Ins::get(1)])];
    assert_eq!(verdict("(lam (a b) (if (lt a b) (sub a b) b))", branch), Verdict::Accepted);
}

#[test]
fn the_toy_table_rejects_its_mutant() {
    let v = verdict("(lam (a b) (sub a b))", vec![Ins::get(1), Ins::get(0), Ins::row("sub")]);
    assert!(matches!(v, Verdict::Rejected(..)), "{v:?}");
}

/// A comparison the toy has no row for is read from the table given, so the term is not covered (it panicked when the
/// condition was checked against wasm's table and the row looked up in the toy's).
#[test]
fn a_comparison_the_toy_lacks_is_not_covered() {
    let code = vec![Ins::get(0), Ins::get(1), Ins::row("lt"), Ins::If(vec![Ins::get(0)], vec![Ins::get(1)])]; // well-formed, so the shape check passes
    let v = verdict("(lam (a b) (if (le a b) a b))", code);
    assert!(matches!(&v, Verdict::NotCovered(m) if m.ends_with("takes: a row the target's table lacks or holds in another class")), "{v:?}");
}

/// The source reading names its cause from the list the builder uses (`shape.rs#Why`): a comparison as a value where
/// the table has the row, the missing row where it has none.
#[test]
fn the_source_reading_names_why_a_position_is_outside_it() {
    let code = || vec![Ins::get(0), Ins::get(1), Ins::row("sub")];
    for (src, why) in [("(lam (a b) (sub (lt a b) b))", "a comparison used as a value"), ("(lam (a b) (add a b))", "a row the target's table lacks or holds in another class")] {
        let v = verdict(src, code());
        assert_eq!(v, Verdict::NotCovered(format!("position 0 is outside what the source reading takes: {why}")), "{src}");
    }
}

/// The toy has no `eq` row, and `Ctor::CallIndirect` (whose dispatch tests an index with `eq_bit`, never a row lookup)
/// exists for every table: the toy's verdicts stand.
#[test]
fn a_table_without_eq_still_gates() {
    assert!(toy().row("eq").is_none());
    assert_eq!(verdict("(lam (a b) (sub a b))", vec![Ins::get(0), Ins::get(1), Ins::row("sub")]), Verdict::Accepted);
}

/// The toy copies `local.get` whole, so it keeps `frame_slot`; its own `sub` is not one.
#[test]
fn the_toy_keeps_the_frame_slot_field_of_the_rows_it_copies() {
    let t = toy();
    assert!(t.frame_slot("local.get"));
    assert!(!t.frame_slot("sub"));
}

/// The two causes the gate gives before any code is compared: a condition that is no comparison stops the source
/// reading of its position, and a `Rec`'s own name as a value stops the reading of the whole term (`reach::closures`),
/// so `read_var`'s own `OwnName` is not the one reported here. `Why::Misfit` has no test here: a fragment whose numbering
/// is not the gate's is `Rejected(Pairing)` before the source reading runs.
#[test]
fn a_condition_and_an_own_name_are_named_as_causes() {
    let code = || vec![Ins::get(0), Ins::get(1), Ins::row("sub")];
    let not_covered = |src, m: &str| assert_eq!(verdict(src, code()), Verdict::NotCovered(m.to_string()), "{src}");
    not_covered("(lam (a b) (if a a b))", "position 0 is outside what the source reading takes: an `If` whose condition is no comparison");
    not_covered("(rec f (a b) (sub a f))", "the module is outside what the source reading takes: a `Rec`'s own name used as a value");
}
