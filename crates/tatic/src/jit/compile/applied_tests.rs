//! The applied entry's tests: the pipeline compiles a term as its call (`spec_check::applied`), one row per kind of entry.
use crate::testing::op;
use super::*;
use crate::lang::eval::apply_term;
use crate::support::samples::{factorial, gcd, source};

/// A root `Rec` of `n` binders whose tree size is exactly `size` (at least `3n + 14`): its base case is padding over
/// the first binder, which no fold removes: an odd tree of `add`s, or for an even size an `if` over two of them.
fn padded_rec(s: &mut TermStore, n: usize, size: u64) -> Hash {
    fn pad(s: &mut TermStore, k: u64, leaf: Hash) -> Hash {
        if k == 1 {
            return leaf;
        }
        let r = k - 1;
        let k1 = if (r / 2) % 2 == 1 { r / 2 } else { r / 2 + 1 };
        let (a, b) = (pad(s, k1, leaf), pad(s, r - k1, leaf));
        s.prim(op("add"), a, b)
    }
    let a1 = s.var(n as u32 - 1);
    let p = size - (3 * n as u64 + 8);
    let base = if p % 2 == 1 {
        pad(s, p, a1)
    } else {
        let zero = s.lit(0);
        let c = s.prim(op("lt"), a1, zero);
        let y = pad(s, p - 5, a1);
        s.if_(c, a1, y)
    };
    let (f, one) = (s.var(n as u32), s.lit(1));
    let dec = s.prim(op("sub"), a1, one);
    let mut call = s.app(f, dec);
    for i in 2..=n {
        let a = s.var((n - i) as u32);
        call = s.app(call, a);
    }
    let one = s.lit(1);
    let cond = s.prim(op("le"), a1, one);
    let mut body = s.if_(cond, base, call);
    for _ in 0..n {
        body = s.abs(body);
    }
    s.rec(body)
}

/// One row per kind of entry: the engine compiles the call `applied(h, n)` (`spec_check.rs`'s header), so a chain at
/// its count is `h`, a root `Rec` is the one a wrapper calls, and an entry that answers a function takes the binders
/// its call passes.
#[test]
fn each_kind_of_entry_compiles_from_its_call() {
    use crate::testing::ins_mutate::{body_pos, with_record};
    use crate::verify::spec_check::applied;
    use tatic_wasm::machine::Ins;
    let sample = |s: &TermStore, h: Hash, c: &Compiled, args: &[i64]| {
        assert_eq!(apply_term(&c.term.0, c.term.1, args), apply_term(s, h, args), "{args:?}");
    };

    // a chain at its count: `h` itself, the module `try_compile` builds, the body in the entry
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (x y) (add x y))");
    let c = compile_specialised_why(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap();
    assert_eq!((c.frag.arity, c.term.1), (2, h));
    assert_eq!(c.frag.wat(), try_compile(&s, h).unwrap().wat());
    assert_eq!(body_pos(&c.frag), c.frag.entry_pos);

    // a root `Rec`: the applied term as it stands (nothing to specialise), its entry a wrapper that calls the loop
    let mut s = TermStore::new();
    let h = factorial(&mut s);
    let c = compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()).unwrap();
    let (st, a) = applied(&s, h, 1).unwrap();
    assert_eq!((c.frag.arity, c.term.1), (1, a));
    assert!(crate::jit::specialise::specialise(&st, a, &crate::verify::spec_check::Laws::default()).trace.is_empty());
    assert_eq!(c.frag.wat(), try_compile(&st, a).unwrap().wat());
    let Some((Ins::Call(p), _)) = c.frag.entry().code.split_last() else { panic!("the entry is not a wrapper") };
    assert_ne!(*p, c.frag.entry_pos);
    assert_eq!(body_pos(&c.frag), *p);
    sample(&s, h, &c, &[6]);

    // `body_pos` on edited fragments: gets out of order, an extra instruction, width 0
    let mut s = TermStore::new();
    let h = gcd(&mut s);
    let wrapper = || compile_specialised_why(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap().frag;
    let (p, entry_pos) = (body_pos(&wrapper()), wrapper().entry_pos);
    assert_ne!(p, entry_pos);
    for edit in [
        (|mut e: tatic_wasm::machine::Entry| { e.code.swap(0, 1); e }) as fn(_) -> _,
        |mut e| { let at = e.code.len() - 1; e.code.insert(at, Ins::konst(0)); e },
        |mut e| { e.width = 0; e.code = vec![e.code.pop().unwrap()]; e },
    ] {
        assert_eq!(body_pos(&with_record(wrapper(), entry_pos, edit)), entry_pos);
    }

    // an entry that answers a function, at the count its call passes: the binders of the call
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (x) ((lam (a b) (add a b)) x))");
    let c = compile_specialised_why(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap();
    assert_eq!(c.frag.arity, 2);
    assert_ne!(c.term.1, h);
    sample(&s, h, &c, &[3, 4]);

    // a chain called short: the module has the chain's arity, which the engine declines at this count
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (x y) (add x y))");
    assert_eq!(compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()).unwrap().frag.arity, 2);

    // an entry that answers a function and returns a `Rec` called short
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (x) ((rec f (a b) (if (le a 0) b (f (sub a 1) (add b a)))) x))");
    let c = compile_specialised_why(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap();
    assert_eq!(c.frag.arity, 2);
    assert_ne!(c.term.1, h);
    sample(&s, h, &c, &[4, 3]);

    // a count of 0 on a closed term the specialiser leaves alone
    let mut s = TermStore::new();
    let h = source(&mut s, "((rec f (n) (if (le n 1) 1 (mul n (f (sub n 1))))) 5)");
    let c = compile_specialised_why(&s, h, 0, &crate::verify::spec_check::Laws::default()).unwrap();
    assert_eq!((c.frag.arity, c.term.1), (0, h));

    // an open term has no applied term
    let mut s = TermStore::new();
    let v = s.var(1);
    let h = s.abs(v);
    assert!(matches!(compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()), Err(Decline::Outside(Why::Open))));

    // a root `Rec` within `3n` of the tree limit: the `3n` nodes of the call decide
    for n in [1usize, 2] {
        let mut s = TermStore::new();
        let over = padded_rec(&mut s, n, MAX_TREE_NODES + 1 - 3 * n as u64);
        assert_eq!(tree_size(&s, over), MAX_TREE_NODES + 1 - 3 * n as u64);
        assert_eq!(compile_specialised_why(&s, over, n, &crate::verify::spec_check::Laws::default()).err(), Some(Decline::TooLarge), "n = {n}");
        let at = padded_rec(&mut s, n, MAX_TREE_NODES - 3 * n as u64);
        let c = compile_specialised_why(&s, at, n, &crate::verify::spec_check::Laws::default()).unwrap_or_else(|d| panic!("n = {n}: {d:?}"));
        assert_eq!(tree_size(&c.term.0, c.term.1), MAX_TREE_NODES, "n = {n}");
        assert_eq!(c.frag.arity, n);
    }
}
