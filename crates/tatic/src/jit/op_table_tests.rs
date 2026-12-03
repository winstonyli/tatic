//! The wasm table (`tatic_wasm::wasm::table`) checked three ways per row:
//! the interpreter (`eval::apply_term`), the production lowering run under
//! wasmtime, and the row's kernel circuit (its `meaning`) by `def_eq`. A row
//! that prints the wrong line, or whose circuit means something else,
//! fails here. Eval runs a row's `value` at 64 bits and is held to wasmtime;
//! every 2-to-1 row's circuit is held to its `value` at the check's width, so
//! a row whose meaning depends on the width (a shift count, an unsigned
//! compare) is checked narrow too. Out of its domain (`value` is `None`)
//! wasmtime must trap (by zero at `y = 0`, by overflow at `(MIN, -1)`) and eval must fail, and every row's domain circuit must
//! equal the value's domain: both sides of the gate read the one table, so
//! these are the domain's only checks. Rows with no source operator have their
//! values held to `u64` at 64 bits (`closure_word_rows_agree_with_u64_at_n64`).

use std::time::Instant;

use tatic_kernel::{app2, def_eq};
use tatic_wasm::encoding::{constant_n, dom_true, lit, Cx};
use tatic_wasm::machine::{Class, Machine, Row, Table, K};
use tatic_wasm::ops::Dom;

use crate::jit::compile::try_compile;
use crate::jit::shape::is_comparison;
use crate::lang::eval::{apply_term, EvalError};
use crate::lang::term::{PrimOp, TermStore};

/// `ir_fuzz.rs`'s edges less `MIN + 1`, `-7` and `7`: the full set took 4-6 s
/// (`mul`'s circuit nearly all of it), against the plan's 1 s for a default
/// test, so it runs ignored (`op_table_agrees_at_n64_on_all_edges`).
const EDGES: [i64; 5] = [i64::MIN, -1, 0, 1, i64::MAX];

/// A 2-to-1 row's circuit at width `n`, over the table `t`.
fn circuit(t: &Table, row: &Row, n: usize) -> tatic_kernel::Expr {
    (row.meaning)(&mut Cx::default(), &Machine { n, fw: 0, table: t }, 0)
}

fn mask(n: usize, v: u64) -> u64 {
    if n == 64 { v } else { v & ((1u64 << n) - 1) }
}

fn sign_extend(n: usize, v: u64) -> i64 {
    ((v << (64 - n)) as i64) >> (64 - n)
}

/// `\a b. a OP b` for a word row, `\a b. if a OP b then 1 else 0` for a bit row.
fn source(s: &mut TermStore, p: PrimOp, kind: K) -> crate::lang::term::Hash {
    let (a, b) = (s.var(1), s.var(0));
    let e = s.prim(p, a, b);
    let body = match kind {
        K::W => e,
        K::B => {
            let (one, zero) = (s.lit(1), s.lit(0));
            s.if_(e, one, zero)
        }
    };
    let inner = s.abs(body);
    s.abs(inner)
}

/// Runs every pair through each source operator's row at width `n`, eval against wasmtime (both at 64 bits, operands
/// sign-extended from `n`), then every row's circuit against its value at `n` and its domain circuit against its
/// value's domain; prints each row's time. The lowering and eval read the global table, so a modified `t` changes only
/// the circuit and domain checks.
fn agree(t: &Table, n: usize, pairs: &dyn Fn() -> Box<dyn Iterator<Item = (u64, u64)>>) {
    let engine = wasmtime::Engine::default();
    for p in PrimOp::ALL {
        let o = t.row(p.name()).expect("every source operator has a row");
        let start = Instant::now();
        let mut s = TermStore::new();
        let pushed = o.class.push().expect("a source operator's row pushes its result");
        let h = source(&mut s, p, pushed);
        let frag = try_compile(&s, h).unwrap_or_else(|| panic!("{p:?}: source should compile"));
        let bytes = wat::parse_str(&frag.wat()).expect("lowered WAT parses");
        let module = wasmtime::Module::new(&engine, &bytes).expect("lowered WAT validates");
        let mut store = wasmtime::Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[]).expect("instantiates");
        let f = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").expect("exports f");
        for (x, y) in pairs() {
            let (x, y) = (mask(n, x), mask(n, y));
            let (sx, sy) = (sign_extend(n, x), sign_extend(n, y));
            // wasmtime first: it is the independent check of the domain
            let wasm = f.call(&mut store, (sx, sy));
            if (o.value.expect("a 2-to-1 row has a value"))(64, sx, sy).is_none() {
                let trap = wasm.expect_err("wasm should trap out of the domain").downcast::<wasmtime::Trap>();
                let want = if sy == 0 { wasmtime::Trap::IntegerDivisionByZero } else { wasmtime::Trap::IntegerOverflow };
                assert_eq!(trap.ok(), Some(want), "{} at ({x:#x}, {y:#x})", o.name);
                assert_eq!(apply_term(&s, h, &[sx, sy]), Err(EvalError::DivisionError), "{} at ({x:#x}, {y:#x})", o.name);
                continue;
            }
            let wasm = wasm.unwrap_or_else(|e| panic!("{} at ({x:#x}, {y:#x}): wasm disagrees with the domain: {e}", o.name));
            let r_eval = apply_term(&s, h, &[sx, sy]).expect("in the domain");
            assert_eq!(r_eval, wasm, "{} at ({x:#x}, {y:#x}): eval {r_eval:#x} vs wasm {wasm:#x}", o.name);
        }
        println!("row {} eval and wasm done {} ms", o.name, start.elapsed().as_millis());
    }
    for name in t.names() {
        let r = t.row(name).expect("a listed row");
        let start = Instant::now();
        let dom = constant_n(r.dom.circuit, n);
        let term = r.value.map(|_| circuit(t, r, n));
        let out_w = if r.class == Class::Bit { 1 } else { n };
        for (x, y) in pairs() {
            let (x, y) = (mask(n, x), mask(n, y));
            let v = r.value.map(|f| f(n, sign_extend(n, x), sign_extend(n, y)));
            let want = v.map_or(true, |v| v.is_some());
            let got = app2(dom.clone(), lit(n, x as u128), lit(n, y as u128));
            assert!(def_eq(&got, &lit(1, want as u128)), "{name} at n = {n}: ({x:#x}, {y:#x}): domain circuit is not the value's domain ({want})");
            if let (Some(term), Some(Some(v))) = (&term, v) {
                let v = mask(out_w, v as u64);
                let got = app2(term.clone(), lit(n, x as u128), lit(n, y as u128));
                assert!(def_eq(&got, &lit(out_w, v as u128)), "{name} at n = {n}: ({x:#x}, {y:#x}): circuit is not its value {v:#x}");
            }
        }
        println!("row {name} circuit done {} ms", start.elapsed().as_millis());
    }
}

/// Every source operator has a row, `PrimOp::row` is the row its name finds (`ALL` is in discriminant order, which the
/// index relies on), and `is_comparison` is the Bit class.
#[test]
fn every_prim_op_with_a_row_names_it() {
    for (i, p) in PrimOp::ALL.into_iter().enumerate() {
        assert_eq!(p as usize, i, "{p:?}");
        let row = tatic_wasm::wasm::table().row(p.name()).expect("every source operator has a row");
        assert_eq!(p.row() as *const Row, row as *const Row, "{p:?}");
        assert_eq!(is_comparison(p), row.class == Class::Bit, "{p:?}");
    }
}

/// A row has a value on `i64` operands exactly when it is 2-to-1 (`Word` or `Bit`): eval runs every source operator
/// through it.
#[test]
fn a_row_has_a_value_exactly_when_it_is_two_to_one() {
    let t = tatic_wasm::wasm::table();
    for name in t.names() {
        let r = t.row(name).expect("a listed row");
        assert_eq!(r.value.is_some(), matches!(r.class, Class::Word | Class::Bit), "{name}");
    }
}

#[test]
fn op_table_agrees_at_n64_on_edges() {
    agree(tatic_wasm::wasm::table(), 64, &|| Box::new(EDGES.iter().flat_map(|&x| EDGES.iter().map(move |&y| (x as u64, y as u64)))));
}

/// Goal 4's 8 edges, every pair.
#[test]
#[ignore]
fn op_table_agrees_at_n64_on_all_edges() {
    use crate::testing::ir_fuzz::EDGES;
    agree(tatic_wasm::wasm::table(), 64, &|| Box::new(EDGES.iter().flat_map(|&x| EDGES.iter().map(move |&y| (x as u64, y as u64)))));
}

#[test]
#[ignore]
fn op_table_agrees_at_n8_exhaustive() {
    agree(tatic_wasm::wasm::table(), 8, &|| Box::new((0..256u64).flat_map(|x| (0..256u64).map(move |y| (x, y)))));
}

/// `table()`'s rows with the row `name` replaced by `f` of it.
fn with_row(name: &str, f: impl Fn(Row) -> Row) -> Table {
    let t = tatic_wasm::wasm::table();
    Table::new(t.names().into_iter().map(|n| {
        let r = *t.row(n).expect("a listed row");
        if n == name { f(r) } else { r }
    }).collect())
}

/// `mod`'s value with its domain on the wrong operand says (5, 0) is in the domain, where wasmtime traps.
#[test]
#[should_panic(expected = "wasm disagrees with the domain")]
fn agree_catches_a_domain_on_the_wrong_operand() {
    let t = with_row("mod", |r| Row { value: Some(|_, x, _| (x != 0).then_some(0)), ..r });
    agree(&t, 8, &|| Box::new([(5u64, 0u64)].into_iter()));
}

/// `mod`'s domain circuit constant true while its value keeps `y != 0`: the two disagree at (5, 0).
#[test]
#[should_panic(expected = "domain circuit is not the value's domain")]
fn agree_catches_a_domain_circuit_that_is_not_the_values() {
    let t = with_row("mod", |r| Row { dom: Dom { circuit: dom_true }, ..r });
    agree(&t, 8, &|| Box::new([(5u64, 0u64)].into_iter()));
}

/// `div`'s domain and value hold at a narrow width's own `MIN` (`MIN_n / -1` is outside the domain at width `n`, though
/// it fits the `i64` the value takes), against wasmtime on the sign-extended operands and the circuits by `def_eq`.
#[test]
fn div_is_partial_at_each_widths_own_min() {
    for (n, min) in [(4usize, 0x8u64), (8, 0x80)] {
        let all = (1u64 << n) - 1;
        let pairs = [(min, all), (min, 1), (min - 1, all), (1, 0), (0, all), (all, all), (min, 2), (min + 1, all)];
        agree(tatic_wasm::wasm::table(), n, &|| Box::new(pairs.into_iter()));
    }
}

/// `div`'s domain circuit that is only `y != 0` (`mod`'s) misses `(MIN_n, -1)`, where the value says out of the domain.
#[test]
#[should_panic(expected = "domain circuit is not the value's domain")]
fn agree_catches_a_div_domain_that_misses_min_over_minus_one() {
    let t = with_row("div", |r| Row { dom: Dom::NONZERO_SECOND, ..r });
    agree(&t, 8, &|| Box::new([(0x80u64, 0xffu64)].into_iter()));
}

/// `div`'s value that wraps `MIN / -1` (the old convention) says it is in the domain, where wasmtime traps.
#[test]
#[should_panic(expected = "wasm disagrees with the domain")]
fn agree_catches_a_div_value_that_wraps_min_over_minus_one() {
    let t = with_row("div", |r| Row { value: Some(|_, x, y| (y != 0).then(|| x.wrapping_div(y))), ..r });
    agree(&t, 64, &|| Box::new([(i64::MIN as u64, u64::MAX)].into_iter()));
}

/// `div`'s circuit that is `mod`'s computes another value in the domain.
#[test]
#[should_panic(expected = "circuit is not its value")]
fn agree_catches_a_div_circuit_that_is_another_operator() {
    let t = with_row("div", |r| Row { meaning: |_c, m: &Machine, _| tatic_wasm::encoding::constant_n(tatic_wasm::encoding::rem_s, m.n), ..r });
    agree(&t, 8, &|| Box::new([(7u64, 2u64)].into_iter()));
}

/// The closure word's rows at n = 64 on the edges, against `u64`: the shifts shift by the amount's low 6 bits, `or` is
/// `|`, `wrap` keeps the low 32 bits, `extend` is the identity (the rows have no source operator, so no wasmtime
/// check), `lt_u` is unsigned `<`, and `i32.const` pushes its operand as an unsigned 32-bit word. Each circuit equality is paired with its value + 1.
#[test]
fn closure_word_rows_agree_with_u64_at_n64() {
    use tatic_kernel::{app, app3, lam, var};
    use tatic_wasm::encoding::bv_ty;
    let t = tatic_wasm::wasm::table();
    let n = 64;
    let edges: [u64; 10] = [0, 1, 31, 32, 63, 64, 100, (1 << 31) - 1, 1 << 32, u64::MAX];
    let l = |v: u64| lit(n, v as u128);
    let same = |got: tatic_kernel::Expr, want: u64, what: &str| {
        assert!(def_eq(&got, &l(want)), "{what}: not {want:#x}");
        assert!(!def_eq(&got, &l(want.wrapping_add(1))), "{what}: also {:#x}", want.wrapping_add(1));
    };
    for (name, f) in [
        ("shl", (|a: u64, b: u64| a.wrapping_shl(b as u32 % 64)) as fn(u64, u64) -> u64),
        ("shr_u", |a, b| a.wrapping_shr(b as u32 % 64)),
        ("or", |a, b| a | b),
    ] {
        let row = t.row(name).expect("a closure word row");
        let term = circuit(t, row, n);
        for &a in &edges {
            for &b in &edges {
                assert_eq!((row.value.expect("a word row has a value"))(64, a as i64, b as i64), Some(f(a, b) as i64), "{name}'s value {a:#x} {b:#x}");
                same(app2(term.clone(), l(a), l(b)), f(a, b), &format!("{name} {a:#x} {b:#x}"));
            }
        }
    }
    let lt_u = t.row("lt_u").expect("lt_u row").value.expect("lt_u has a value");
    for &a in &edges {
        for &b in &edges {
            assert_eq!(lt_u(n, a as i64, b as i64), Some((a < b) as i64), "lt_u's value {a:#x} {b:#x}");
        }
    }
    let wrap = circuit(t, t.row("wrap").expect("wrap row"), n);
    let extend = circuit(t, t.row("extend").expect("extend row"), n);
    for &a in &edges {
        same(app(wrap.clone(), l(a)), a & 0xffff_ffff, &format!("wrap {a:#x}"));
        if a < 1 << 32 {
            same(app(extend.clone(), l(a)), a, &format!("extend {a:#x}"));
        }
    }
    let row = t.row("i32.const").expect("i32.const row");
    let m = Machine { n, fw: 0, table: t };
    for (operand, want) in [(7i64, 7u64), (-1, 0xffff_ffff)] {
        let op = (row.meaning)(&mut Cx::default(), &m, operand);
        same(app3(op, m.frame(&[]), bv_ty(n), lam(bv_ty(n), var(0))), want, &format!("i32.const {operand}"));
        assert_eq!((row.line)(operand), format!("i32.const {operand}"));
    }
}

/// The memory rows on the real `$alloc`, under wasmtime: `alloc` answers the pointer and bumps it by the size; a `store`
/// then a `load` at one address and offset answers the word; stores at offsets 0 and 8 of one block do not interfere.
/// This is the instance the layout argument uses (spec D3, Trusted base), not a kernel-visible axiom. Each instruction
/// is the table row's own printed line.
#[test]
fn memory_rows_agree_with_wasmtime_on_alloc() {
    let t = tatic_wasm::wasm::table();
    let line = |name: &str, k: i64| (t.row(name).unwrap_or_else(|| panic!("no row {name}")).line)(k);
    let mut w = String::from("(module\n");
    crate::jit::lower_wat::templates::emit_allocator(&mut w);
    w.push_str(&format!("  (func (export \"bump\") (param i32) (result i32) local.get 0 {})\n", line("alloc", 0)));
    w.push_str(&format!(
        "  (func (export \"cells\") (param i64) (result i64 i64 i64) (local $p i32)
    i32.const 16 {alloc} local.set $p
    local.get $p local.get 0 {s0}
    local.get $p local.get 0 i64.const 1 i64.add {s8}
    local.get $p {l0} local.get $p {l8} local.get $p {l8} local.get 0 i64.sub)\n)\n",
        alloc = line("alloc", 0),
        s0 = line("store", 0),
        s8 = line("store", 8),
        l0 = line("load", 0),
        l8 = line("load", 8),
    ));
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, wat::parse_str(&w).expect("the memory rows' lines parse")).expect("validates");
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).expect("instantiates");
    let bump = instance.get_typed_func::<i32, i32>(&mut store, "bump").expect("exports bump");
    let cells = instance.get_typed_func::<i64, (i64, i64, i64)>(&mut store, "cells").expect("exports cells");
    // the first block is at 0, the next at the size before it: the pointer bumped by each size
    assert_eq!([24, 8, 8].map(|n| bump.call(&mut store, n).unwrap()), [0, 24, 32]);
    // then each call takes a 16-byte block: the word stored at offset 0 reads back at 0, offset 8 holds the next word, so the
    // two cells did not interfere, and a load reads what a store wrote (`i64.load offset=8` is `x + 1`, minus `x` is 1)
    for x in [0, 7, -1, i64::MAX] {
        assert_eq!(cells.call(&mut store, x).unwrap(), (x, x.wrapping_add(1), 1), "x = {x}");
    }
    assert_eq!((line("alloc", 5), line("load", 8), line("store", 16)), ("call $alloc".into(), "i64.load offset=8".into(), "i64.store offset=16".into()));
}

/// `shl`'s value with its count taken mod 64 at every width, as it was before `value` took one: at n = 8, `1 << 8` is 0
/// mod 2^8 where the circuit, taking the count mod 8, gives 1.
#[test]
#[should_panic(expected = "circuit is not its value")]
fn agree_catches_a_shift_value_that_ignores_the_width() {
    let t = with_row("shl", |r| Row { value: Some(|_, x, y| Some(x.wrapping_shl(y as u32))), ..r });
    agree(&t, 8, &|| Box::new([(1u64, 8u64)].into_iter()));
}
