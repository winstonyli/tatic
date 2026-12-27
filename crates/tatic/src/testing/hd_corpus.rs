//! The 25 Hacker's Delight routines of `docs/corpora/hd-own/cases.txt` as the prefix text of `docs/syntax.md`. The file
//! is baked in (church-bv bakes the same file). Each case is `name<TAB>term` in
//! the loop's term language, which differs from the source language in three operators: its `lt` is unsigned (`lt_u`
//! here), and `shl1(a, 0)` and `shr1(a, 0)` shift by one (`(shl a 1)`, `(shr_u a 1)`).

const CASES: &str = include_str!("../../../../docs/corpora/hd-own/cases.txt");

/// The operators the two languages share by name.
const SAME: [&str; 5] = ["add", "sub", "and", "or", "xor"];

/// Every case as (name, prefix text). Panics naming the line on a case outside the translation's rule.
pub(crate) fn routines() -> Vec<(&'static str, String)> {
    let mut out = Vec::new();
    for (i, line) in CASES.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let (name, term) = line.split_once('\t').unwrap_or_else(|| panic!("cases.txt line {}: no tab: {line}", i + 1));
        let text = to_prefix(term).unwrap_or_else(|e| panic!("cases.txt line {} ({name}): {e}", i + 1));
        out.push((name, text));
    }
    out
}

/// `term` closed over the variables it uses, in the order `x y z`.
fn to_prefix(term: &str) -> Result<String, String> {
    let mut p = Reader { src: term.as_bytes(), at: 0, used: [false; 3], lenient: false };
    let body = p.whole()?;
    let binders: Vec<&str> = ["x", "y", "z"].into_iter().zip(p.used).filter(|(_, u)| *u).map(|(v, _)| v).collect();
    if binders.is_empty() {
        return Err("the term uses no variable".into());
    }
    Ok(format!("(lam ({}) {body})", binders.join(" ")))
}

/// `term` closed over the first `k` of `x y z`, used or not: a side of a law, whose two sides bind the same variables.
/// A shift's second operand is not read (church-bv's `show` prints what it holds, and it shifts by one whatever that
/// is). `Err` on a variable beyond the `k`.
pub(crate) fn prefix_over(term: &str, k: usize) -> Result<String, String> {
    let mut p = Reader { src: term.as_bytes(), at: 0, used: [false; 3], lenient: true };
    let body = p.whole()?;
    if let Some(v) = (k..3).find(|v| p.used[*v]) {
        return Err(format!("`{}` is beyond the {k} binders", ["x", "y", "z"][v]));
    }
    Ok(format!("(lam ({}) {body})", ["x", "y", "z"][..k].join(" ")))
}

struct Reader<'a> {
    src: &'a [u8],
    at: usize,
    used: [bool; 3],
    /// A shift's second operand may be anything.
    lenient: bool,
}

impl Reader<'_> {
    /// The term, with nothing after it.
    fn whole(&mut self) -> Result<String, String> {
        let body = self.term()?;
        self.ws();
        if self.at != self.src.len() {
            return Err(format!("text after the term at byte {}", self.at));
        }
        Ok(body)
    }

    fn ws(&mut self) {
        while self.src.get(self.at) == Some(&b' ') {
            self.at += 1;
        }
    }

    /// The next byte must be `c`.
    fn eat(&mut self, c: u8) -> Result<(), String> {
        self.ws();
        if self.src.get(self.at) != Some(&c) {
            return Err(format!("wanted `{}` at byte {}", c as char, self.at));
        }
        self.at += 1;
        Ok(())
    }

    /// A variable, a literal, or `f(a, b)`.
    fn term(&mut self) -> Result<String, String> {
        self.ws();
        let start = self.at;
        while self.src.get(self.at).is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'-') {
            self.at += 1;
        }
        let atom = std::str::from_utf8(&self.src[start..self.at]).expect("ASCII");
        if atom.is_empty() {
            return Err(format!("wanted a term at byte {start}"));
        }
        self.ws();
        if self.src.get(self.at) != Some(&b'(') {
            if let Some(v) = ["x", "y", "z"].iter().position(|v| *v == atom) {
                self.used[v] = true;
                return Ok(atom.to_string());
            }
            return atom.parse::<i64>().map(|n| n.to_string()).map_err(|_| format!("`{atom}` is not a variable or a literal"));
        }
        self.eat(b'(')?;
        let a = self.term()?;
        self.eat(b',')?;
        let b = self.term()?;
        self.eat(b')')?;
        match atom {
            "lt" => Ok(format!("(lt_u {a} {b})")),
            "shl1" | "shr1" if b != "0" && !self.lenient => Err(format!("`{atom}` with a second operand that is not 0: {b}")),
            "shl1" => Ok(format!("(shl {a} 1)")),
            "shr1" => Ok(format!("(shr_u {a} 1)")),
            f if SAME.contains(&f) => Ok(format!("({f} {a} {b})")),
            f => Err(format!("unknown operator `{f}`")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_translation_is_the_specs() {
        for (term, want) in [
            ("and(x, sub(0, x))", "(lam (x) (and x (sub 0 x)))"),
            ("add(and(x, y), shr1(xor(x, y), 0))", "(lam (x y) (add (and x y) (shr_u (xor x y) 1)))"),
            ("add(xor(x, y), shl1(and(x, y), 0))", "(lam (x y) (add (xor x y) (shl (and x y) 1)))"),
            ("xor(y, and(xor(x, y), sub(0, lt(x, y))))", "(lam (x y) (xor y (and (xor x y) (sub 0 (lt_u x y)))))"),
        ] {
            assert_eq!(to_prefix(term).as_deref(), Ok(want), "{term}");
        }
        for term in ["foo(x, y)", "shl1(x, 1)"] {
            assert!(to_prefix(term).is_err(), "{term}");
        }
    }

    #[test]
    fn prefix_over_closes_over_k_binders() {
        assert_eq!(prefix_over("x", 2).as_deref(), Ok("(lam (x y) x)"));
        assert_eq!(prefix_over("shl1(x, 1)", 1).as_deref(), Ok("(lam (x) (shl x 1))"));
        assert_eq!(prefix_over("0", 1).as_deref(), Ok("(lam (x) 0)"));
        assert!(prefix_over("add(x, y)", 1).is_err());
    }

    #[test]
    fn there_are_25_routines_and_each_parses() {
        let all = routines();
        assert_eq!(all.len(), 25);
        for (name, text) in all {
            let mut s = crate::lang::term::TermStore::new();
            crate::support::samples::source(&mut s, &text);
            assert!(!name.is_empty());
        }
    }
}
