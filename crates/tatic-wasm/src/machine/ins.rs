//! The table row instruction `Ins::Row(RowIns)`: the row's fields are private to this module, so a row exists only
//! as one of the five constructors built it (or a clone or move of such a row). The constructors check nothing, so a
//! test builds an ill-formed row the same way.
use super::Ins;

/// A table row instruction's payload: the row `name` and its `operand` (0 for a 2-to-1 row).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowIns {
    name: &'static str,
    operand: i64,
}

impl RowIns {
    /// The row's name.
    pub fn name(&self) -> &'static str {
        self.name
    }
    /// The row's operand.
    pub fn operand(&self) -> i64 {
        self.operand
    }
    /// The name and the operand.
    pub fn parts(&self) -> (&'static str, i64) {
        (self.name, self.operand)
    }
}

/// The one place a table row instruction is built.
impl Ins {
    /// The row `name` at operand `operand`.
    pub fn at(name: &'static str, operand: i64) -> Ins {
        Ins::Row(RowIns { name, operand })
    }
    /// The row `name`, operand 0 (a 2-to-1 row, or one that prints no operand).
    pub fn row(name: &'static str) -> Ins {
        Ins::at(name, 0)
    }
    /// `local.get` of frame slot `i`.
    pub fn get(i: i64) -> Ins {
        Ins::at("local.get", i)
    }
    /// `local.set` of frame slot `i`.
    pub fn set(i: i64) -> Ins {
        Ins::at("local.set", i)
    }
    /// `const v`.
    pub fn konst(v: i64) -> Ins {
        Ins::at("const", v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(i: Ins) -> (&'static str, i64) {
        let Ins::Row(r) = i else { panic!("not a row") };
        r.parts()
    }

    /// The constructors build the rows the lowering's literals spelled: the name, and the operand (0 for `row`).
    #[test]
    fn ins_constructors_build_the_literal_rows() {
        assert_eq!(parts(Ins::at("load", 8)), ("load", 8));
        assert_eq!(parts(Ins::row("add")), ("add", 0));
        assert_eq!(parts(Ins::get(3)), ("local.get", 3));
        assert_eq!(parts(Ins::set(-1)), ("local.set", -1));
        assert_eq!(parts(Ins::konst(i64::MIN)), ("const", i64::MIN));
    }
}
