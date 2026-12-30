//! Content-addressed term store for a small higher-order language.
//!
//! Every term is identified by the BLAKE3 hash of its structure, so two
//! independently-built terms that are syntactically identical always share
//! one hash. That hash doubles as the cache key the JIT engine uses to
//! recognize "this exact transformation again" without re-inspecting the
//! term graph.

use hashbrown::HashMap;

pub type Hash = blake3::Hash;

/// A source operator: a handle on its `Class::Word` row of `tatic_wasm::wasm::table`. The row is the operator, so a
/// new Word row is an operator with no edit here; two handles are equal when their rows' names are, and a handle
/// prints as that name.
#[derive(Clone, Copy)]
pub struct PrimOp(&'static tatic_wasm::machine::Row);

impl PrimOp {
    /// The operator of that name: a `Class::Word` row of `tatic_wasm::wasm::table()`.
    pub fn named(name: &str) -> Option<PrimOp> {
        tatic_wasm::wasm::table().row(name).filter(|r| r.class == tatic_wasm::machine::Class::Word).map(PrimOp)
    }

    /// Every operator, in table order: each `Class::Word` row of `tatic_wasm::wasm::table()`. A generator that draws
    /// "any operator" takes this list, so a new row is drawn with no edit there.
    pub fn all() -> Vec<PrimOp> {
        let t = tatic_wasm::wasm::table();
        t.names().into_iter().filter_map(|n| t.row(n).filter(|r| r.class == tatic_wasm::machine::Class::Word).map(PrimOp)).collect()
    }

    /// The row's name, which is the operator's name in the source text.
    pub fn name(self) -> &'static str {
        self.0.name
    }

    /// The `tatic_wasm::wasm::table` row that runs this operator; `div` and `mod` are partial rows (`i64.div_s` and
    /// `i64.rem_s` trap where the source errors).
    pub fn row(self) -> &'static tatic_wasm::machine::Row {
        self.0
    }

    /// The operator's value on `x` and `y` at width 64, the row's own value function: `None` outside the operator's
    /// domain (`div` and `mod` by zero, `div` of the least integer by -1). `eval`, the fold step's checker and the
    /// specialiser call this one function, so a fold agrees with `eval` by construction.
    pub fn value(self, x: i64, y: i64) -> Option<i64> {
        self.row().value.expect("a 2-to-1 row has a value")(64, x, y)
    }

    /// Whether the operator has a value on every pair of words (`Dom::total`): every operator but `div` and `mod`.
    pub fn total(self) -> bool {
        self.row().dom.total
    }
}

impl PartialEq for PrimOp {
    fn eq(&self, other: &PrimOp) -> bool {
        self.name() == other.name()
    }
}

impl Eq for PrimOp {}

impl std::fmt::Debug for PrimOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// A node in the term graph. Children are referenced by content hash, not
/// by pointer, so structurally-equal subterms are automatically shared.
///
/// - `Var(i)` is a de Bruijn index (0 = innermost binder).
/// - `Abs(body)` is a plain (non-recursive) lambda.
/// - `Rec(inner)` ties a knot: within `inner`'s scope, one extra outer
///   variable slot is bound to the whole `Rec` term itself, giving direct
///   self-recursion (`inner` is typically an `Abs`-chain, one `Abs` per
///   parameter, with the innermost body allowed to call back through that
///   extra slot).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Term {
    Var(u32),
    Lit(i64),
    Prim(PrimOp, Hash, Hash),
    If(Hash, Hash, Hash),
    Abs(Hash),
    App(Hash, Hash),
    Rec(Hash),
}

impl Term {
    fn write_bytes(&self, buf: &mut Vec<u8>) {
        match self {
            Term::Var(i) => {
                buf.push(0);
                buf.extend_from_slice(&i.to_le_bytes());
            }
            Term::Lit(n) => {
                buf.push(1);
                buf.extend_from_slice(&n.to_le_bytes());
            }
            Term::Prim(op, a, b) => {
                // The operator is its name. No delimiter: the tag and the buffer's length (the name, then two
                // 32-byte hashes) fix the name's length.
                buf.push(2);
                buf.extend_from_slice(op.name().as_bytes());
                buf.extend_from_slice(a.as_bytes());
                buf.extend_from_slice(b.as_bytes());
            }
            Term::If(c, t, e) => {
                buf.push(3);
                buf.extend_from_slice(c.as_bytes());
                buf.extend_from_slice(t.as_bytes());
                buf.extend_from_slice(e.as_bytes());
            }
            Term::Abs(body) => {
                buf.push(4);
                buf.extend_from_slice(body.as_bytes());
            }
            Term::App(f, a) => {
                buf.push(5);
                buf.extend_from_slice(f.as_bytes());
                buf.extend_from_slice(a.as_bytes());
            }
            Term::Rec(inner) => {
                buf.push(6);
                buf.extend_from_slice(inner.as_bytes());
            }
        }
    }

    /// This node with each child hash replaced by `f(child, binders)`, called once per child in field order
    /// (`Prim` a b, `If` c t e, `App` f a). `binders` is how many binders the child sits under relative to this
    /// node: 1 for the body of an `Abs` and for the inner term of a `Rec` (which binds its own slot), else 0.
    /// The one place that knows a node's shape for a walk or a rebuild; intern the result in the store it belongs to.
    pub fn map_subterms(self, mut f: impl FnMut(Hash, u32) -> Hash) -> Term {
        match self {
            t @ (Term::Var(_) | Term::Lit(_)) => t,
            Term::Prim(op, a, b) => {
                let (a, b) = (f(a, 0), f(b, 0));
                Term::Prim(op, a, b)
            }
            Term::If(c, t, e) => {
                let (c, t, e) = (f(c, 0), f(t, 0), f(e, 0));
                Term::If(c, t, e)
            }
            Term::Abs(b) => Term::Abs(f(b, 1)),
            Term::App(g, a) => {
                let (g, a) = (f(g, 0), f(a, 0));
                Term::App(g, a)
            }
            Term::Rec(b) => Term::Rec(f(b, 1)),
        }
    }

    /// The children as `(hash, binders)` in field order, `binders` as in [`Term::map_subterms`]. Owns its items, so
    /// it does not borrow the term or the store.
    pub fn subterms(&self) -> impl Iterator<Item = (Hash, u32)> + use<> {
        let (mut out, mut n) = ([None; 3], 0);
        self.clone().map_subterms(|c, b| {
            out[n] = Some((c, b));
            n += 1;
            c
        });
        out.into_iter().flatten()
    }

    fn content_hash(&self) -> Hash {
        // 128 comfortably covers every variant's own worst case (`If`'s 3
        // `Hash`es is the largest, at 1 + 3*32 = 97 bytes) -- undersizing
        // this just means `write_bytes` forces one extra reallocation (to
        // the same 128, since `Vec` doubles) on every `If`/`Prim`/`App`
        // node interned, for no benefit.
        let mut buf = Vec::with_capacity(128);
        self.write_bytes(&mut buf);
        blake3::hash(&buf)
    }
}

/// Hash-consing store: interns [`Term`] nodes and lets callers resolve a
/// content [`Hash`] back to its [`Term`].
#[derive(Default)]
pub struct TermStore {
    terms: Vec<Term>,
    /// Each hash's index into `terms`.
    by_hash: HashMap<Hash, usize>,
}

impl TermStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// Intern a term, returning its content hash. Structurally identical
    /// terms are deduplicated and share storage.
    pub fn intern(&mut self, term: Term) -> Hash {
        let hash = term.content_hash();
        if let Some(id) = self.by_hash.get(&hash) {
            debug_assert_eq!(self.terms[*id], term, "blake3 collision or bug");
            return hash;
        }
        self.by_hash.insert(hash, self.terms.len());
        self.terms.push(term);
        hash
    }

    pub fn resolve(&self, hash: Hash) -> &Term {
        let id = self
            .by_hash
            .get(&hash)
            .expect("term hash not present in this store");
        &self.terms[*id]
    }

    pub fn len(&self) -> usize {
        self.terms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    // --- convenience builders -------------------------------------------

    pub fn var(&mut self, i: u32) -> Hash {
        self.intern(Term::Var(i))
    }

    pub fn lit(&mut self, n: i64) -> Hash {
        self.intern(Term::Lit(n))
    }

    pub fn prim(&mut self, op: PrimOp, a: Hash, b: Hash) -> Hash {
        self.intern(Term::Prim(op, a, b))
    }

    pub fn if_(&mut self, c: Hash, t: Hash, e: Hash) -> Hash {
        self.intern(Term::If(c, t, e))
    }

    pub fn abs(&mut self, body: Hash) -> Hash {
        self.intern(Term::Abs(body))
    }

    pub fn app(&mut self, f: Hash, a: Hash) -> Hash {
        self.intern(Term::App(f, a))
    }

    /// `f a b`, i.e. `(f a) b`.
    pub fn app2(&mut self, f: Hash, a: Hash, b: Hash) -> Hash {
        let fa = self.app(f, a);
        self.app(fa, b)
    }

    pub fn rec(&mut self, inner: Hash) -> Hash {
        self.intern(Term::Rec(inner))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::op;

    /// An operator is exactly a `Word` row of the table: the reader, `eval` and the compiler have no other list.
    #[test]
    fn named_is_exactly_the_word_rows() {
        let t = tatic_wasm::wasm::table();
        let mut words = Vec::new();
        for n in t.names() {
            let word = t.row(n).expect("a listed name has a row").class == tatic_wasm::machine::Class::Word;
            assert_eq!(PrimOp::named(n).is_some(), word, "{n}");
            if word {
                words.push(n);
            }
        }
        assert_eq!(words, ["add", "sub", "mul", "div", "mod", "lt", "le", "eq", "lt_u", "shl", "shr_u", "or", "and", "xor"]);
        assert_eq!(PrimOp::named("add"), PrimOp::named("add"));
        assert_ne!(PrimOp::named("add"), PrimOp::named("sub"));
        assert_eq!(format!("{:?}", PrimOp::named("add").unwrap()), "add");
        assert!(PrimOp::named("nope").is_none());
    }

    /// The rows' values at width 64: wrapping `add`, truncating `div`, `mod` with the dividend's sign, comparisons as
    /// 1 or 0, and `None` outside the domain.
    #[test]
    fn prim_op_value_is_the_rows_value_at_width_64() {
        for (op, x, y, want) in [
            (op("add"), 7, 2, Some(9)),
            (op("add"), i64::MAX, 1, Some(i64::MIN)),
            (op("sub"), 2, 7, Some(-5)),
            (op("mul"), -3, 4, Some(-12)),
            (op("div"), -7, 2, Some(-3)),
            (op("mod"), -7, 2, Some(-1)),
            (op("mod"), i64::MIN, -1, Some(0)),
            (op("lt"), 2, 7, Some(1)),
            (op("le"), 7, 7, Some(1)),
            (op("eq"), 7, 2, Some(0)),
            (op("div"), 7, 0, None),
            (op("mod"), 7, 0, None),
            (op("div"), i64::MIN, -1, None),
            (op("and"), 12, 10, Some(8)),
            (op("xor"), 12, 10, Some(6)),
        ] {
            assert_eq!(op.value(x, y), want, "{op:?} {x} {y}");
        }
    }

    #[test]
    fn structurally_identical_terms_share_a_hash() {
        let mut a = TermStore::new();
        let mut b = TermStore::new();

        let one_a = a.lit(1);
        let two_a = a.lit(2);
        let sum_a = a.prim(op("add"), one_a, two_a);

        // Build the exact same term independently, in a different store.
        let two_b = b.lit(2);
        let one_b = b.lit(1);
        let sum_b = b.prim(op("add"), one_b, two_b);

        assert_eq!(sum_a, sum_b);
    }

    #[test]
    fn interning_deduplicates_within_a_store() {
        let mut s = TermStore::new();
        let before = s.len();
        let h1 = s.lit(42);
        let h2 = s.lit(42);
        assert_eq!(h1, h2);
        assert_eq!(s.len(), before + 1);
    }

    #[test]
    fn subterms_and_map_subterms_agree_on_every_variant() {
        let mut s = TermStore::new();
        let (x, y, z) = (s.var(0), s.lit(1), s.lit(2));
        let abs = Term::Abs(x);
        let all = [
            (Term::Var(3), vec![]),
            (Term::Lit(4), vec![]),
            (Term::Prim(op("add"), x, y), vec![(x, 0), (y, 0)]),
            (Term::If(x, y, z), vec![(x, 0), (y, 0), (z, 0)]),
            (abs.clone(), vec![(x, 1)]),
            (Term::App(x, y), vec![(x, 0), (y, 0)]),
            (Term::Rec(x), vec![(x, 1)]),
        ];
        for (t, kids) in all {
            assert_eq!(t.subterms().collect::<Vec<_>>(), kids, "{t:?}");
            // The map visits the same pairs in the same order, and rebuilds the same variant.
            let mut seen = Vec::new();
            let rebuilt = t.clone().map_subterms(|c, b| {
                seen.push((c, b));
                z
            });
            assert_eq!(seen, kids, "{t:?}");
            assert_eq!(std::mem::discriminant(&rebuilt), std::mem::discriminant(&t));
            assert_eq!(rebuilt.subterms().map(|(c, _)| c).collect::<Vec<_>>(), vec![z; kids.len()]);
        }
    }

    #[test]
    fn distinct_terms_get_distinct_hashes() {
        let mut s = TermStore::new();
        let a = s.lit(1);
        let b = s.lit(2);
        assert_ne!(a, b);
    }
}
