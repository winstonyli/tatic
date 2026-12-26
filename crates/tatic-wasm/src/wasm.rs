//! The wasm table: the `i64` rows the lowering emits and the machine runs (`ops.rs` builds them).
use super::*;
use machine::{low, Class, Table};
use ops::{alloc_row, circuit_row, const_row, i32_const_row, load_row, local_get_row, local_set_row, store_row, unary_row, Dom};

/// The wasm rows: `const`, `local.get`, `local.set`, the memory rows `alloc` `load` `store` (over the abstract memory, `ops.rs`), the word rows `add` `sub` `mul` `div` `mod` (`div` and `mod` partial: `Dom::DIV`, `Dom::NONZERO_SECOND`), the word rows `shl` `shr_u` `or` `and` `xor`, the unary rows `wrap` `extend`, `i32.const`, and the comparisons `lt` `le` `eq` `lt_u`, word rows that answer 0 or 1. Every word row is
/// a source operator (tatic's `PrimOp::named`). Each 2-to-1 row carries its value at a width `n`
/// (`Row::value`; shift counts taken mod `n`, as wasm takes them mod 64), which eval runs at 64. Built once per process: every reader (the lowering,
/// the gate's two sides, the fragment predicate, eval) shares this one table.
pub fn table() -> &'static Table {
    static TABLE: std::sync::OnceLock<Table> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| Table::new(vec![
        const_row(),
        local_get_row(),
        local_set_row(),
        circuit_row!("add", Class::Word, add, "i64.add", |_, x, y| Some(x.wrapping_add(y))),
        circuit_row!("sub", Class::Word, sub, "i64.sub", |_, x, y| Some(x.wrapping_sub(y))),
        circuit_row!("mul", Class::Word, mul, "i64.mul", |_, x, y| Some(x.wrapping_mul(y))),
        circuit_row!("div", Class::Word, div_s, "i64.div_s", |n, x, y| (y != 0 && !(y == -1 && x == i64::MIN >> (64 - n))).then(|| x / y), Dom::DIV),
        circuit_row!("mod", Class::Word, rem_s, "i64.rem_s", |_, x, y| (y != 0).then(|| x.wrapping_rem(y)), Dom::NONZERO_SECOND),
        circuit_row!("lt", Class::Word, lt_s_word, "i64.lt_s\ni64.extend_i32_u", |_, x, y| Some((x < y) as i64)),
        circuit_row!("le", Class::Word, le_s_word, "i64.le_s\ni64.extend_i32_u", |_, x, y| Some((x <= y) as i64)),
        circuit_row!("eq", Class::Word, eq_word, "i64.eq\ni64.extend_i32_u", |_, x, y| Some((x == y) as i64)),
        circuit_row!("lt_u", Class::Word, lt_word, "i64.lt_u\ni64.extend_i32_u", |n, x, y| Some((low(n, x) < low(n, y)) as i64)),
        circuit_row!("shl", Class::Word, shl, "i64.shl", |n, x, y| Some(x.wrapping_shl((low(n, y) % n as u64) as u32))),
        circuit_row!("shr_u", Class::Word, shr_u, "i64.shr_u", |n, x, y| Some(low(n, x).wrapping_shr((low(n, y) % n as u64) as u32) as i64)),
        circuit_row!("or", Class::Word, or_bv, "i64.or", |_, x, y| Some(x | y)),
        circuit_row!("and", Class::Word, and_bv, "i64.and", |_, x, y| Some(x & y)),
        circuit_row!("xor", Class::Word, xor_bv, "i64.xor", |_, x, y| Some(x ^ y)),
        unary_row!("wrap", wrap, "i32.wrap_i64"),
        unary_row!("extend", extend, "i64.extend_i32_u"),
        i32_const_row(),
        alloc_row(),
        load_row(),
        store_row(),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use machine::Machine;

    /// Every row of `table()` at n = 8, frame width 2: a `Word` row's meaning infers `V -> V -> V`,
    /// a `Const` row's (`const` at operand 3, `local.get` at operands 0 and 1) `Fr -> Pi R:Sort0. (V -> R) -> R` (`Machine::operand_ty`);
    /// every row's domain circuit infers `V -> V -> Bv_1`.
    #[test]
    fn wasm_rows_are_closed_and_typed() {
        let n = 8;
        let t = table();
        let m = Machine { n, fw: 2, table: t };
        let v = bv_ty(n);
        assert_eq!(t.names(), ["const", "local.get", "local.set", "add", "sub", "mul", "div", "mod", "lt", "le", "eq", "lt_u", "shl", "shr_u", "or", "and", "xor", "wrap", "extend", "i32.const", "alloc", "load", "store"]);
        let cases: [(&str, i64); 24] = [
            ("const", 3), ("local.get", 0), ("local.get", 1), ("local.set", 1), ("add", 0), ("sub", 0), ("mul", 0), ("div", 0), ("mod", 0), ("lt", 0), ("le", 0), ("eq", 0), ("lt_u", 0),
            ("shl", 0), ("shr_u", 0), ("or", 0), ("and", 0), ("xor", 0), ("wrap", 0), ("extend", 0), ("i32.const", 7), ("alloc", 0), ("load", 8), ("store", 8),
        ];
        for (name, operand) in cases {
            let row = t.row(name).unwrap_or_else(|| panic!("no row {name}"));
            let want = match row.class {
                Class::Const => m.operand_ty(),
                Class::Set => m.setter_ty(),
                Class::Word => arrow(v.clone(), arrow(v.clone(), v.clone())),
                Class::Unary => arrow(v.clone(), v.clone()),
                Class::Mem11 => m.mem_op_ty(1, true),
                Class::Mem20 => m.mem_op_ty(2, false),
            };
            let dom = infer(&Ctx::new(), &constant_n(row.dom.circuit, n)).unwrap_or_else(|e| panic!("{name} domain: {e}"));
            assert!(def_eq(&dom, &arrow(v.clone(), arrow(v.clone(), bv_ty(1)))), "{name}: domain has the wrong type");
            // Only Word sites are guarded (`ops::Dom`), so a partial row of any other class would run unguarded.
            if row.class != Class::Word {
                let total = constant_n(row.dom.circuit, n);
                assert!(def_eq(&total, &constant_n(dom_true, n)), "{name}: a {:?} row must be total", row.class);
            }
            let term = (row.meaning)(&mut Cx::default(), &m, operand);
            let got = infer(&Ctx::new(), &term).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert!(def_eq(&got, &want), "{name} ({}) has the wrong type", (row.line)(operand));
        }
    }

    /// A row admits an operand exactly where its printed line depends on it, and those are the rows whose meaning
    /// depends on it too (definitional equality, not structural): the six that print one (`alloc` prints none).
    #[test]
    fn the_operand_rule_admits_exactly_the_rows_that_print_it() {
        let t = table();
        let m = Machine { n: 8, fw: 2, table: t };
        let names = t.names();
        assert_eq!(names.len(), 23);
        let mut reads: Vec<&str> = names.iter().copied().filter(|n| t.row(n).unwrap().reads_operand(1)).collect();
        reads.sort();
        assert_eq!(reads, ["const", "i32.const", "load", "local.get", "local.set", "store"]);
        for name in names {
            let row = t.row(name).unwrap();
            let (a, b) = ((row.meaning)(&mut Cx::default(), &m, 0), (row.meaning)(&mut Cx::default(), &m, 1));
            assert_eq!(def_eq(&a, &b), !row.reads_operand(1), "{name}: the meaning and the line disagree on the operand");
        }
    }

    /// The rows whose operand is a frame slot are exactly `local.get` and `local.set` (`Row::frame_slot`, which the shape
    /// check and `Entry::locals` read).
    #[test]
    fn the_frame_slot_rows_are_local_get_and_local_set() {
        let t = table();
        let slots: Vec<&str> = t.names().into_iter().filter(|n| t.row(n).unwrap().frame_slot).collect();
        assert_eq!(slots, ["local.get", "local.set"]);
        assert!(!t.frame_slot("add") && !t.frame_slot("no such row"));
    }
}
