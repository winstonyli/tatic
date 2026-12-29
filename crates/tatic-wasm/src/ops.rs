//! The wasm `i64` rows' meaning builders and lines (spec 2026-11-08-v07-straight-line-gate-design.md, section 4;
//! `wasm::table` lists them). The lowering prints a row's line and the machine runs its meaning, so a row is the one
//! place the two meet; `wasm_rows_are_closed_and_typed` and tatic's table check guard it.
use super::*;
use machine::{mkpair, Machine, Row};

/// Where a row has a value, as a closed `V -> V -> Bv_1` at width `n`, which the machine and the source side both put
/// in front of every Word site (`choose(dom x y, rest(op x y), z)`). Read only at Word sites. On `i64` operands the
/// row's `value` says the same by answering `None` (tatic's table check holds the two together).
#[derive(Clone, Copy)]
pub struct Dom {
    pub circuit: fn(usize) -> Expr,
    /// The domain is everywhere: the row has a value on every pair of words (tatic's table check holds this to `value`).
    pub total: bool,
}

impl Dom {
    /// A total row's domain: everywhere.
    pub const TOTAL: Dom = Dom { circuit: dom_true, total: true };
    /// A divisor's domain: the second operand is not 0 (`mod`; `i64.rem_s` traps there, and the source errors).
    pub const NONZERO_SECOND: Dom = Dom { circuit: nonzero_second, total: false };
    /// `div`'s domain: the second operand is not 0, and the pair is not (MIN, -1) of the width (`i64.div_s` traps at
    /// both, and the source errors).
    pub const DIV: Dom = Dom { circuit: div_domain, total: false };
}

/// The `const` row: operand `v` is the word, masked to the machine's width, constant in the frame (`\_:Fr. v`), and
/// prints `i64.const {v}`.
pub fn const_row() -> Row {
    Row {
        name: "const",
        class: machine::Class::Const,
        meaning: |c, m: &Machine, v| m.handing(c, &|_, _| lit(m.n, (v as u64 as u128) & low_bits(m.n))),
        dom: Dom::TOTAL,
        value: None,
        line: |v| format!("i64.const {v}"),
        frame_slot: false,
    }
}

/// The `i32.const` row: operand `v` is an `i32` constant, the word is its low 32 bits as an unsigned number (the width
/// of `i32.wrap_i64`'s result; `-1` is `0xffff_ffff`), constant in the frame, and it prints `i32.const {v}`.
pub fn i32_const_row() -> Row {
    Row {
        name: "i32.const",
        line: |v| format!("i32.const {v}"),
        meaning: |c, m: &Machine, v| m.handing(c, &|_, _| lit(m.n, (v as u32 as u128) & low_bits(m.n))),
        ..const_row()
    }
}

/// The `local.get` row: operand `i` is the frame slot, the meaning is the frame's projection at `i` (it fails at or
/// past the frame's width), and it prints `local.get {i}`.
pub fn local_get_row() -> Row {
    Row {
        name: "local.get",
        class: machine::Class::Const,
        meaning: |c, m: &Machine, i| m.getter(c, i as usize),
        dom: Dom::TOTAL,
        value: None,
        line: |i| format!("local.get {i}"),
        frame_slot: true,
    }
}

/// The `local.set` row: operand `i` is the parameter slot written; the meaning is the frame rebuilt with slot `i`
/// replaced (`Machine::setter`), and it prints `local.set {i}`.
pub fn local_set_row() -> Row {
    Row {
        name: "local.set",
        class: machine::Class::Set,
        meaning: |c, m: &Machine, i| m.setter(c, i as usize),
        dom: Dom::TOTAL,
        value: None,
        line: |i| format!("local.set {i}"),
        frame_slot: true,
    }
}

/// A 2-to-1 row whose meaning is the closed circuit `$build` at the machine's width (built once per width and
/// generation, `constant_n`) and whose line is the fixed `$line`; its value (`Row::value`) is `$value`, and its
/// domain is `$dom`, or `Dom::TOTAL` when omitted.
macro_rules! circuit_row {
    ($name:literal, $class:expr, $build:expr, $line:literal, $value:expr) => {
        circuit_row!($name, $class, $build, $line, $value, $crate::ops::Dom::TOTAL)
    };
    ($name:literal, $class:expr, $build:expr, $line:literal, $value:expr, $dom:expr) => {
        machine::Row {
            name: $name,
            class: $class,
            meaning: |_c, m: &machine::Machine, _| constant_n($build, m.n),
            dom: $dom,
            value: Some($value),
            line: |_| $line.to_string(),
            frame_slot: false,
        }
    };
}
pub(crate) use circuit_row;

/// A 1-to-1 row (`Class::Unary`) whose meaning is the closed circuit `$build : V -> V` at the machine's width and whose line is the
/// fixed `$line`. A unary site has no domain: it is unguarded, so the row's `dom` is `Dom::TOTAL` and never read.
macro_rules! unary_row {
    ($name:literal, $build:expr, $line:literal) => {
        machine::Row {
            name: $name,
            class: machine::Class::Unary,
            meaning: |_c, m: &machine::Machine, _| constant_n($build, m.n),
            dom: $crate::ops::Dom::TOTAL,
            value: None,
            line: |_| $line.to_string(),
            frame_slot: false,
        }
    };
}
pub(crate) use unary_row;

/// A memory row's operator: `\Mem al nx ld st (x_1..x_p : V) (mu : Mem). body`, `body` given those binders as
/// `[Mem, al, nx, ld, st, x.., mu]`. Its type is `Machine::mem_op_ty`.
fn mem_operator(m: &Machine, p: usize, body: &dyn Fn(&mut Cx, &Machine, &[At]) -> Expr) -> Expr {
    let v = m.v();
    let mut tys: Vec<Ty> = vec![
        ty!(|_c, _x| sort(0)),
        ty!(|c, x| arrow(c.at(x[0]), arrow(v, v))),
        ty!(|c, x| arrow(c.at(x[0]), arrow(v, c.at(x[0])))),
        ty!(|c, x| arrow(c.at(x[0]), arrow(v, arrow(v, v)))),
        ty!(|c, x| arrow(c.at(x[0]), arrow(v, arrow(v, arrow(v, c.at(x[0])))))),
    ];
    tys.extend((0..p).map(|_| ty!(|_c, _x| v)));
    tys.push(ty!(|c, x| c.at(x[0])));
    tele(&mut Cx::default(), &tys, &mut vec![], &lam, &mut |c, x| body(c, m, x))
}

/// The `alloc` row (`call $alloc`, no operand): pops a size `n`, pushes the address of a fresh block and the memory
/// after it, `\n mu. (al mu n, nx mu n)`.
pub fn alloc_row() -> Row {
    Row {
        name: "alloc",
        class: machine::Class::Mem11,
        meaning: |_c, m: &Machine, _| {
            mem_operator(m, 1, &|c, _, x| {
                let (n, mu) = (c.at(x[5]), c.at(x[6]));
                mkpair(c.at(x[0]), app2(c.at(x[1]), mu, n), app2(c.at(x[2]), mu, n))
            })
        },
        dom: Dom::TOTAL,
        value: None,
        line: |_| "call $alloc".to_string(),
        frame_slot: false,
    }
}

/// The `load` row (`i64.load offset=k`, the operand the byte offset): pops an address, pushes the word at offset `k`
/// and leaves the memory, `\a mu. (ld mu a k, mu)`.
pub fn load_row() -> Row {
    Row {
        name: "load",
        class: machine::Class::Mem11,
        meaning: |_c, m: &Machine, k| {
            mem_operator(m, 1, &|c, m, x| {
                let (a, mu) = (c.at(x[5]), c.at(x[6]));
                mkpair(c.at(x[0]), apps(c.at(x[3]), vec![mu, a, lit(m.n, k as u128)]), mu)
            })
        },
        dom: Dom::TOTAL,
        value: None,
        line: |k| format!("i64.load offset={k}"),
        frame_slot: false,
    }
}

/// The `store` row (`i64.store offset=k`, the operand the byte offset): pops a value (on top) and an address, writes
/// the value at offset `k`, `\a v mu. st mu a k v`.
pub fn store_row() -> Row {
    Row {
        name: "store",
        class: machine::Class::Mem20,
        meaning: |_c, m: &Machine, k| {
            mem_operator(m, 2, &|c, m, x| {
                let (a, v, mu) = (c.at(x[5]), c.at(x[6]), c.at(x[7]));
                apps(c.at(x[4]), vec![mu, a, lit(m.n, k as u128), v])
            })
        },
        dom: Dom::TOTAL,
        value: None,
        line: |k| format!("i64.store offset={k}"),
        frame_slot: false,
    }
}
