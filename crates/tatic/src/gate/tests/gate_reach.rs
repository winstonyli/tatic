//! The gate's own reading of the callee classes (`gate/reach.rs`): a flat module of closures of two widths is
//! `Accepted` when its flows keep the widths apart, and `NotCovered` for each way a call could reach a closure of another
//! width. The refusals are tested against the gate with `compile::build_unchecked`'s IR lowered by the width rule
//! (`testing::width_reach::by_width`), so the gate cannot lean on `compile::build`'s own decline, which these modules would
//! not get past.

use tatic_wasm::machine::Ins;

use super::gate::{big, checked, compiled, gate_big, lowered_with, rewrite_code, unchecked};
use crate::testing::ins_mutate::table_index;
use crate::jit::compile::build;
use crate::jit::JitEngine;
use crate::lang::term::TermStore;
use crate::gate::reach::closures;
use crate::gate::Verdict;
use crate::support::samples::source;

/// Two closure values of different arity, each called only at its own: flat, not unary, and every flow keeps one width.
const TWO_WIDTHS: &str = "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (add (f x) (g x 2)))))";

/// A known call returns an arity-2 closure and the call passes both its arguments, beside an arity-1 closure.
const RETURNED_AT_ITS_WIDTH: &str =
    "(lam (x) (let (f (lam (a) (add a 1))) (add (f x) ((lam (a) (if (lt 0 a) (lam (b c) (add b c)) (lam (b c) (sub b c)))) x 3 4))))";

/// Each way a call reaches a closure of another width, in a module that is not unary (it has a closure of arity 2).
const CROSSED: &[(&str, &str)] = &[
    (
        "a partial application of a two-argument closure",
        "(lam (x) (let (f (lam (a b) (add a b))) (let (g (lam (a) (add a 1))) (add (g x) (let (h (f x)) (h 2))))))",
    ),
    (
        "an over-application of a one-argument closure",
        "(lam (x) (let (g (lam (a b) (add a b))) (let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (add (g x 1) (f x 2)))))",
    ),
    (
        "an `if` between closures of two arities, then called",
        "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (let (h (if (lt 0 x) f g)) (h x)))))",
    ),
    (
        "closures of two arities passed through an unknown call",
        "(lam (x) (let (id (lam (c) c)) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (add (let (h (id f)) (h x)) (let (k (id g)) (k x 2)))))))",
    ),
    (
        "a closure returned from a known call and over-applied by one argument too few",
        "(lam (x) (let (f (lam (a) (add a 1))) (add (f x) ((lam (a) (if (lt 0 a) (lam (b c) (add b c)) (lam (b c) (sub b c)))) x 3))))",
    ),
    (
        "a closure captured by another and called there at another width",
        "(lam (x) (let (g (lam (a b) (add a b))) (let (h (lam (y) (g y))) (h x))))",
    ),
];

#[test]
fn a_flat_module_of_two_widths_whose_flows_keep_them_apart_is_accepted_and_installed() {
    for (name, src) in [("two widths", TWO_WIDTHS), ("a closure returned at its width", RETURNED_AT_ITS_WIDTH)] {
        let (s, h, frag) = lowered_with(src, checked);
        let shown = format!("{:?}", frag.module);
        let widths: std::collections::BTreeSet<usize> =
            frag.records().iter().flatten().filter(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer).map(|r| r.width).collect();
        assert!(widths.len() >= 2, "{name}: closures of one width in {shown}");
        let v = gate_big(s, h, frag);
        assert_eq!(v, Verdict::Accepted, "{name}: {shown}");
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let mut jit = JitEngine::new();
        for n in [-3i64, 0, 5, 1000] {
            assert_eq!(jit.apply(&s, h, &[n]), crate::lang::eval::apply_term(&s, h, &[n]), "{name} at {n}");
        }
        assert_eq!(jit.stats.compiled, 1, "{name}: {:?}", jit.stats);
    }
}

#[test]
fn every_way_a_call_reaches_a_closure_of_another_width_is_not_covered() {
    for (what, src) in CROSSED {
        let (s, h, frag) = lowered_with(src, unchecked);
        let mut probe = TermStore::new();
        let ph = source(&mut probe, src);
        assert!(build(&probe, ph).is_none(), "{what}: `compile::build` accepts it, so it is not a case the gate must refuse itself");
        let shown = format!("{:?}", frag.module);
        assert!(closures(&s, h).is_none(), "{what}: the check shows it safe");
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::NotCovered(m) if m.contains("outside what the source reading takes")), "{what}: {v:?} for {shown}");
    }
}

/// A call whose table is swapped in the accepted module's code reaches the wrong width's set (or a table past the list): the gate refuses it.
#[test]
fn a_call_with_its_width_swapped_in_an_accepted_module_is_not_accepted() {
    let mut swapped = 0;
    for src in [TWO_WIDTHS, RETURNED_AT_ITS_WIDTH] {
        for (from, to) in [(0usize, 1usize), (1, 0), (0, 2)] {
            let (s, h, frag) = lowered_with(src, checked);
            let shown = format!("{:?}", frag.module);
            let hit = std::cell::Cell::new(false);
            let bad = rewrite_code(frag, &|code| {
                if let Some(i) = code.iter().position(|i| *i == Ins::CallIndirect(from)) {
                    code[i] = Ins::CallIndirect(to);
                    hit.set(true);
                }
            });
            if !hit.get() {
                continue;
            }
            swapped += 1;
            let v = gate_big(s, h, bad);
            assert!(matches!(v, Verdict::Rejected(..) | Verdict::NotCovered(_)), "{from} -> {to}: {v:?} for {shown}");
        }
    }
    assert!(swapped >= 2, "only {swapped} calls swapped");
}

/// A table of a fragment is untrusted data: a width no stack can hold is `Rejected(Shape)`, not an overflow or an
/// allocation the size of the number.
#[test]
fn a_table_of_an_absurd_width_is_rejected() {
    for width in [usize::MAX, usize::MAX - 1, 1 << 60] {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
        frag.tables[0].width = width;
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Shape, _)), "width {width}: {v:?}");
    }
}

/// A table that is not the set of the module's `Pointer` records of its width is `Rejected(Pairing)`: a member dropped,
/// members swapped between the two tables, and a `Pointer` record whose width moved to the other table's (records are
/// indexed by position, entry last, so a record cannot be added without renumbering them). The swap is the case only the
/// table check catches: the others also differ in the per-owner callee comparison.
#[test]
fn a_dropped_table_member_is_rejected() {
    use crate::jit::compile::Item;
    use crate::gate::Layer;
    use tatic_wasm::machine::EnvAccess;
    let mut tried = 0;
    for src in [TWO_WIDTHS, RETURNED_AT_ITS_WIDTH] {
        let base = || lowered_with(src, checked);
        let (_, _, frag) = base();
        let shown = format!("{:?} {:?}", frag.tables, frag.module);
        let (lo, hi) = (table_index(&frag, 2), table_index(&frag, 3));
        assert!(frag.tables.iter().all(|d| !d.members.is_empty()), "an empty table in {shown}");
        let mut cases: Vec<(&str, Box<dyn Fn(&mut crate::jit::compile::CompiledFragment)>)> = vec![
            ("a member dropped", Box::new(move |f| {
                f.tables[hi].members.pop();
            })),
            ("members swapped", Box::new(move |f| {
                let (a, b) = (f.tables[lo].members.clone(), f.tables[hi].members.clone());
                (f.tables[lo].members, f.tables[hi].members) = (b, a);
            })),
        ];
        cases.push(("a record of another width", Box::new(move |f| {
            let entry = f
                .module
                .iter_mut()
                .find_map(|i| match i {
                    Item::Func { entry, .. } if entry.env == EnvAccess::Pointer && entry.width == 2 => Some(entry),
                    _ => None,
                })
                .expect("a Pointer record of width 2");
            entry.width = 3;
        })));
        for (what, mutate) in cases {
            let (s, h, mut frag) = base();
            mutate(&mut frag);
            tried += 1;
            let v = gate_big(s, h, frag);
            assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{what}: {v:?} for {shown}");
        }
    }
    assert_eq!(tried, 6);
}

/// The table list is exactly the reading's distinct classes (`pairing`: every table is named by a site, and no two are
/// equal). A second table equal to the first, which one call names instead (the call's class is still the one it has, so
/// the per-site check passes), is a duplicate: `Rejected(Pairing)`, the only layer that sees it (shape and cycle
/// checks read members, which are the same).
#[test]
fn a_duplicate_of_a_table_that_a_call_names_instead_is_rejected_by_pairing() {
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
    let copy = frag.tables.len();
    frag.tables.push(frag.tables[0].clone());
    let hit = std::cell::Cell::new(false);
    let frag = rewrite_code(frag, &|code| {
        if let Some(i) = code.iter().position(|i| *i == Ins::CallIndirect(0)) {
            code[i] = Ins::CallIndirect(copy);
            hit.set(true);
        }
    });
    assert!(hit.get(), "no call_indirect of table 0 in {:?}", frag.module);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, m) if m.contains("duplicate")), "{v:?}");
}

/// A table no call names is `Rejected(Pairing)`: the list holds the classes the sites name and nothing else. An empty
/// table of a width the module has is a class no site has (a legitimate empty class is named by its site: `twice` and
/// `iterate` stay accepted); a copy of a real table is the duplicate that no call names.
#[test]
fn an_extra_table_no_call_names_is_rejected_by_pairing() {
    use crate::gate::Layer;
    for (what, want) in [("an empty table", "no call names"), ("a copy of a table", "duplicate")] {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
        let extra = if what == "a copy of a table" {
            frag.tables[0].clone()
        } else {
            tatic_wasm::machine::Dispatch { width: frag.tables[0].width, members: vec![] }
        };
        frag.tables.push(extra);
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, m) if m.contains(want)), "{what}: {v:?}");
    }
}

/// What the gate's reading says of a module: its closure calls read flat (every call at its closures' width, the
/// widths of the module's closures differing), nested (every closure value of arity 1), or `closures` is `None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Expect {
    Flat,
    Nested,
    Declined,
}

/// An off-sample probe of the closure width rule: 38 shapes where a closure of one width may reach a call of another
/// through a parameter, a capture, an `If` result, a loop-carried parameter or an over-application, each with the gate's
/// answer. The answers equalled those of the compiler's own flow rule, deleted with it (D4 of the callee-certificate
/// spec; the agreement was checked in 3f755f4 and is no longer rerunnable), on every shape: none differed, so no answer is a ruling. `Declined` is a width that can meet another (a1 to r4
/// but the controls) or a call the walk does not read (a partial application: a3, b2, c2, p9, p11, q6).
pub(crate) const SHAPES: &[(&str, &str, Expect)] = &[
    ("c0-control-same-width", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (g 1 2) n)))", Expect::Flat),
    ("a1-param-rec2-value", "(lam (n) (let (g (rec f (a b) (add (add a b) n))) (if (eq n 1000) (g 1) n)))", Expect::Declined),
    ("a2-param-abs2-value", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (g 1) n)))", Expect::Declined),
    ("a3-param-pap-of-3-to-2", "(lam (n) (let (g (let (a n) (lam (b c) (add (add (add a b) c) n)))) (if (eq n 1000) (g 1) n)))", Expect::Declined),
    ("a4-param-abs3-called-2", "(lam (n) (let (g (lam (x y z) (add (add (add x y) z) n))) (if (eq n 1000) (g 1 2) n)))", Expect::Declined),
    ("b1-capture-abs2", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (let (k 1) (if (eq n 1000) (g k) n))))", Expect::Declined),
    ("b2-capture-pap", "(lam (n) (let (g (let (a n) (lam (b c) (add (add (add a b) c) n)))) (let (k 1) (if (eq n 1000) (g k) n))))", Expect::Declined),
    ("c1-if-result", "(lam (n) (let (h (if (eq n 1000) (lam (x y) (add x y)) (lam (x) (add x n)))) (if (eq n 1000) (h 1) n)))", Expect::Declined),
    ("c2-if-result-pap", "(lam (n) (let (h (if (eq n 1000) (let (a n) (lam (b c) (add (add (add a b) c) n))) (lam (x) (add x n)))) (if (eq n 1000) (h 1) n)))", Expect::Declined),
    ("d1-letbound-value-called-both", "(lam (n) (let (v (lam (x y) (add (add x y) n))) (if (eq n 1000) (v 1) (v 5 6))))", Expect::Declined),
    ("d2-letbound-recursive2", "(lam (n) (let (v (rec f (a b) (if (le a 0) b (f (sub a 1) (add b n))))) (if (eq n 1000) (v 1) n)))", Expect::Declined),
    ("e1-overapp-result-pap", "(lam (n) (let (f ((let (a (add n 3)) (lam (b) (let (k (lam (c d e) (add (add (sub (add (mul a b) c) d) e) n))) k))) 1 2)) (if (eq n 1000) (f 5) n)))", Expect::Declined),
    ("e2-overapp-result-abs2", "(lam (n) (let (f ((let (a (add n 3)) (lam (b) (let (k (lam (c d) (add (sub (add (mul a b) c) d) n))) k))) 1)) (if (eq n 1000) (f 5) n)))", Expect::Declined),
    ("f1-swapped-two-vars", "(lam (n) ((let (g (lam (x y) (add x y))) (lam (h) (if (eq n 1000) (g 1) (h 1 2)))) (lam (x) (add x n))))", Expect::Declined),
    ("f2-swapped-two-vars-unary-ok", "(lam (n) ((let (g (lam (x) (add x n))) (lam (h) (if (eq n 1000) (g 1) (h 1 2)))) (lam (x y) (add x y))))", Expect::Flat),
    ("g1-loop-carried", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (g 1) n) (f (sub k 1) g))) 3 (lam (x y) (add (add x y) n))))", Expect::Declined),
    ("g2-loop-carried-curried-mix", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (g 1) n) (f (sub k 1) g))) 3 (if (eq n 1000) (lam (x y) (add (add x y) n)) (lam (x) (add x n)))))", Expect::Declined),
    ("p1-partial-call-then-call-result", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))", Expect::Declined),
    ("p2-curried-called-with-2", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (g 1 2) n)))", Expect::Flat),
    ("p5-flow-through-param", "(lam (n) (let (g (lam (x y) (add x y))) (let (h g) (if (eq n 1000) (h 1) n))))", Expect::Declined),
    ("p6-poly-id-result-called", "(lam (n) (let (id (lam (k) k)) (if (eq n 1000) (id (lam (x y) (add x y)) 1) n)))", Expect::Declined),
    ("p7-control-overapp-flat", "(lam (n) (let (g (lam (x y) (add x y))) (if (eq n 1000) (g 1 2) n)))", Expect::Flat),
    ("p9-if-callee-mixed", "(lam (n) ((if (eq n 1000) (lam (x y) (add x y)) (lam (x y) (mul x y))) 3 4))", Expect::Declined),
    ("p11-pap-of-rec3", "(lam (n) (let (g ((rec f (a b c) (add (add (add a b) c) n)) n)) (if (eq n 1000) (g 1) n)))", Expect::Declined),
    ("p12-loop-carried-partial", "(lam (n) ((rec f (k g) (if (le k 0) (g 5 6) (f (sub k 1) (g n)))) (if (eq n 1000) 1 0) (lam (x y) (add (add x y) n))))", Expect::Declined),
    ("p13-loop-carried-partial-rare", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (g 5 6) n) (f (sub k 1) (g n)))) 1 (lam (x y) (add (add x y) n))))", Expect::Declined),
    ("q1-param-wellTyped-nonconstant", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))", Expect::Declined),
    ("q2-capture-wellTyped-nonconstant", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))) (let (k 1) (if (eq n 1000) (let (r (g k)) (r 2)) n))))", Expect::Declined),
    ("q3-overapp-result", "(lam (n) (let (f ((let (a n) (lam (k) k)) (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n))))) (if (eq n 1000) (let (r (f 5)) (r 2)) n)))", Expect::Declined),
    ("q4-if-result", "(lam (n) (let (h (if (eq n 7) (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n))) (lam (x y) (sub x y)))) (if (eq n 1000) (let (r (h 1)) (r 2)) n)))", Expect::Declined),
    ("q5-rec-value", "(lam (n) (let (v (rec f (a b) (if (le a 0) b (f (sub a 1) (add b n))))) (if (eq n 1000) (let (r (v 1)) (r 2)) n)))", Expect::Declined),
    ("q6-pap-3-to-2", "(lam (n) (let (g (let (a (mul n n)) (lam (b c) (add (add (mul a b) c) n)))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))", Expect::Declined),
    ("q7-swapped-vars-wellTyped", "(lam (n) ((let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))) (lam (h) (if (eq n 1000) (let (r (g 1)) (r 2)) (h 1 2)))) (lam (x y) (add x y))))", Expect::Declined),
    ("q8-captured-in-rec-loop", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (let (r (g 1)) (r 2)) n) (f (sub k 1) g))) 3 (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))))", Expect::Declined),
    ("r1-nocapture-if-value", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))", Expect::Declined),
    ("r2-nocapture-capture-call", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (let (k 1) (if (eq n 1000) (let (r (g k)) (r 2)) n))))", Expect::Declined),
    ("r3-nocapture-rec-values", "(lam (n) (let (v (if (eq n 5) (rec f (a b) (add a b)) (rec f (a b) (sub a b)))) (if (eq n 1000) (let (r (v 1)) (r 2)) n)))", Expect::Declined),
    ("r4-rec-loop-with-hole", "(lam (n) ((rec f (k m) (if (le k 0) 0 (add (if (eq m 1000) (let (g (if (eq m 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (let (r (g 1)) (r 2))) m) (f (sub k 1) m)))) 3 n))", Expect::Declined),
];

#[test]
fn every_shape_has_its_answer() {
    for &(name, src, want) in SHAPES {
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, src).unwrap_or_else(|e| panic!("{name}: {e}"));
        let got = match closures(&s, h) {
            None => Expect::Declined,
            Some(r) if r.nest => Expect::Nested,
            Some(_) => Expect::Flat,
        };
        assert_eq!(got, want, "{name}: {src}");
    }
}

/// The check is the gate's own: it names none of the builder, the lowering or the IR's flow (`testing/independence.rs`).
#[test]
fn the_width_check_shares_no_code_with_the_builder() {
    crate::testing::independence::assert_independent(
        "gate/reach.rs",
        include_str!("../reach.rs"),
        &["compile", "lower_wat", "ir", "used_as_bare_value"],
        &["jit::shape", "lang::term"],
    );
}

/// A lambda the term uses as a value must have a `Pointer` record, or it is not a member of its class's table and a call
/// that reaches it answers `z` on both sides. A capturing arity-1 closure has the same width either way (`width_check`
/// passes), so only this check sees the record made `Direct`.
#[test]
fn a_closure_value_whose_record_is_not_a_pointer_record_is_rejected() {
    use crate::jit::compile::Item;
    use tatic_wasm::machine::EnvAccess;
    let (s, h, mut frag) = lowered_with("(lam (x) (let (f (lam (a) (add a x))) (f 1)))", checked);
    let shown = format!("{:?}", frag.module);
    let mut hit = false;
    for item in &mut frag.module {
        if let Item::Func { entry, .. } = item
            && entry.env == EnvAccess::Pointer
        {
            entry.env = EnvAccess::Direct;
            hit = true;
        }
    }
    assert!(hit, "no Pointer record in {shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, m) if m.contains("not a Pointer record")), "{v:?} for {shown}");
}

/// A doubling term (`t = t + t`, `DEPTH` times, over a closure call) is a small hash-consed DAG and an exponentially large
/// tree. The check walks the tree, so it is charged per step and gives up past its budget (`NotCovered`) rather than run
/// for exponential time.
#[test]
fn a_doubling_term_exhausts_the_checks_walk_budget_instead_of_running_exponentially() {
    use crate::lang::term::PrimOp;
    const DEPTH: usize = 19;
    let mut s = TermStore::new();
    // `\x. (\f. t_DEPTH) (\a. a + 1)`, with t_0 = f x (f is Var 0, x is Var 1 under `\f`) and t_{i+1} = t_i + t_i.
    let (f, x) = (s.var(0), s.var(1));
    let mut t = s.app(f, x);
    for _ in 0..DEPTH {
        t = s.prim(PrimOp::Add, t, t);
    }
    let (a, one) = (s.var(0), s.lit(1));
    let inc_body = s.prim(PrimOp::Add, a, one);
    let inc = s.abs(inc_body);
    let with_f = s.abs(t);
    let call = s.app(with_f, inc);
    let h = s.abs(call);
    let got = closures(&s, h);
    assert!(got.is_none(), "the walk finished within its budget on a tree of 2^{DEPTH} nodes");
}

/// A fragment's `Item::Text` is untyped scaffolding the gate does not read, and the printed module is its text beside the
/// typed `tables`: a Text that declares a table, an elem segment or a `call_indirect` of its own would put dispatch in the
/// module the machine never sees. Each is `Rejected(Pairing)` (`gate::header_check`), whether in a fresh Text item, in
/// the scaffolding already there, with a space after the paren, or split across two adjacent Text items.
#[test]
fn a_header_text_that_declares_dispatch_is_rejected() {
    use crate::jit::compile::Item;
    use crate::gate::Layer;
    let cases: &[(&str, &[&str])] = &[
        ("an extra elem", &["  (elem (table $t0) (i32.const 9) func $c0)
"]),
        ("an extra table", &["  (table $t9 4 funcref)
"]),
        ("a call_indirect", &["  (func $x call_indirect (type 0))
"]),
        ("a return_call_indirect", &["  (func $x return_call_indirect $t0)
"]),
        ("a spaced elem", &["  (  elem (i32.const 9) func $c0)
"]),
        ("a comment between the paren and the keyword", &["  ( (; c ;) table $t9 4 funcref)
"]),
        ("a line comment between the paren and the keyword", &["  ( ;; c
 elem (i32.const 9) func $c0)
"]),
        ("an inline elem in a table", &["  (table $t9 funcref (elem $c0))
"]),
        ("a start function", &["  (start $c0)
"]),
        ("a data segment", &["  (data (i32.const 0) \"x\")
"]),
        ("an import", &["  (import \"a\" \"b\" (func $x))
"]),
        ("another global", &["  (global $g (mut i32) (i32.const 0))
"]),
        ("another func", &["  (func $x (result i64) i64.const 0)
"]),
        ("another export", &["  (export \"g\" (func $c0))
"]),
        ("a type", &["  (type $t (func))
"]),
        ("an unterminated comment", &["  (; (elem
"]),
        ("a split table", &["  (ta", "ble $t9 4 funcref)
"]),
    ];
    for (what, texts) in cases {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
        for (k, t) in texts.iter().enumerate() {
            frag.module.insert(1 + k, Item::Text(t.to_string()));
        }
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, m) if m.contains("header")), "{what}: {v:?}");
    }
    // in the scaffolding already there (the first Text item)
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
    let Some(Item::Text(w)) = frag.module.first_mut() else { panic!("the module starts with a Text") };
    w.push_str("  (elem (i32.const 9) func $c0)
");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "appended to the header: {v:?}");
    // bare instructions in the allocator (no folded form): the header is the lowering's text exactly, so a forged `$alloc`
    // that edits a table, and a real one with one instruction changed, are rejected, and so is a header whose allocator the
    // fragment's `needs_hp_reset` does not name
    let forged = tatic_wasm::print::header_text(true).replace("i32.add", "i32.const 1 ref.null func table.set $t0 i32.add");
    let changed = tatic_wasm::print::header_text(true).replace("i32.add", "i32.sub");
    for (what, text, hp) in [("a forged allocator", forged, true), ("a changed allocator", changed, true), ("an allocator the flag does not name", tatic_wasm::print::header_text(true), false)] {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
        frag.module[0] = Item::Text(text);
        frag.needs_hp_reset = hp;
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, m) if m.contains("header")), "{what}: {v:?}");
    }
}

/// A table of width 0 is empty (no record has width 0) and prints a type with one parameter where the machine pops none: a
/// call that names it is not the class it has (`Rejected`), and a table no call names is `Rejected(Pairing)` like any
/// other extra table.
#[test]
fn a_table_of_width_zero_is_rejected_named_or_not() {
    use crate::gate::Layer;
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
    let mut empty = frag.tables[0].clone();
    (empty.width, empty.members) = (0, vec![]);
    let zero = frag.tables.len();
    frag.tables.push(empty);
    let unnamed = gate_big(s, h, frag);
    assert!(matches!(&unnamed, Verdict::Rejected(Layer::Pairing, m) if m.contains("no call names")), "no call names it: {unnamed:?}");
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
    let mut empty = frag.tables[0].clone();
    (empty.width, empty.members) = (0, vec![]);
    frag.tables.push(empty);
    let hit = std::cell::Cell::new(false);
    let frag = rewrite_code(frag, &|code| {
        if let Some(i) = code.iter().position(|i| matches!(i, Ins::CallIndirect(_))) {
            code[i] = Ins::CallIndirect(zero);
            hit.set(true);
        }
    });
    assert!(hit.get(), "no call_indirect in {:?}", frag.module);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Shape | Layer::Pairing, _)), "{v:?}");
}

/// The sources of the p1 spike's break attempts (`f_reach_break.rs` on `spike-f-reach5`, cad3ea5): each module has a closure
/// call at several sites, in callees or the entry, over one or two widths. `nested-dispatch-2` differs from the spike's: its pads
/// are called (`d2 (d1 ..)`), since an uncalled closure is in no class.
const BREAK_FIXTURES: &[(&str, &str)] = &[
    ("callee-indirect-tail", "(lam (x) (let (f (lam (y) (y 1))) (f (lam (z) (add z 1)))))"),
    ("over-application", "(lam (x) (let (f (lam (a) (lam (b c) (add (add a b) c)))) (f 1 2 3)))"),
    ("nested-dispatch-2", "((lam (f d1 d2) (d2 (d1 (f (f 1 3) 3)))) (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (add b 2)))) (lam (x) (add x 501)) (lam (x) (add x 502)))"),
    ("carrying-recursion", "((rec f (n g x) (if (le n 0) x (add 1 (f (sub n 1) g (g x))))) 20 (lam (y) (add y 1)) 0)"),
    ("two-closures-one-site", "(lam (x) (let (f (lam (g y) (g y 1))) (add (f (lam (a b) (add a b)) x) (f (lam (a b) (sub a b)) 3))))"),
    ("tail-into-indirect-callee", "(lam (x) (let (f (lam (g y) (g y 1))) (let (h (lam (k y) (f k y))) (h (lam (a b) (add a b)) x))))"),
    ("capturing-closure-callee", "(lam (x) (let (f (lam (g) (g 1))) (f (lam (z) (add z x)))))"),
    (
        "two-widths-in-callees",
        "(lam (x) (add (let (a (lam (p) (p 1))) (a (lam (u) (add u x)))) (let (b (lam (q r) (q r 2))) (b (lam (v w) (mul v w)) 3))))",
    ),
    (
        "over-application-if",
        "(lam (p q r) ((let (a p) (lam (b) (if (lt 0 a) (lam (c) (add (add a b) c)) (lam (c) (add (sub a b) c))))) q r))",
    ),
    ("capturing-if-closure", "(lam (x) (let (g (let (x2 x) (if (lt 0 x2) (lam (y) (add x2 y)) (lam (y) (sub x2 y))))) (g 5)))"),
    (
        "applied-literal-lambdas",
        "(lam (x) (add ((lam (f) (f 1 2)) (lam (a b) (add a b))) ((lam (f) (f 1 2 3)) (lam (a b c) (add (add a b) c)))))",
    ),
];

/// Per fixture, the slot of the unmutated module's verdict and the histogram of its mutants, as of stage 2 (run
/// `2026-12-04-cc-p1-before` had the pre-p1 build's, one table per width: `callee-indirect-tail` `[0, 4, 0, 5, 0]`,
/// `nested-dispatch-2` `[0, 9, 0, 12, 0]`, `two-closures-one-site` `[0, 6, 0, 5, 0]`, `tail-into-indirect-callee` `Some((4,
/// [0, 10, 0, 0, 7]))`, `capturing-closure-callee` `[0, 2, 2, 4, 0]`, `two-widths-in-callees` `None`, the rest as now). The
/// classes print one table per distinct class, so a module has more tables and each retarget to a table of the wrong class
/// is a `Pairing` refusal (where the width's one table made it a no-op or a `Walk` one). `tail-into-indirect-callee` and `two-widths-in-callees` are `Accepted` now (the
/// class of each site, not of each width, has no cycle there); the one `NotCovered` mutant left in the first is a retarget
/// that makes a cycle (`call_cycle` runs before `pairing`). `nested-dispatch-2`'s pads are called now (see its source): an
/// uncalled closure sits in no class, so a mutant of it is dead code and `Accepted`.
const BREAK_BASELINE: &[(&str, Option<(usize, [usize; 5])>)] = &[
    ("callee-indirect-tail", Some((0, [0, 4, 3, 5, 0]))),
    ("over-application", Some((0, [0, 2, 0, 3, 0]))),
    ("nested-dispatch-2", Some((0, [0, 11, 19, 12, 0]))),
    ("carrying-recursion", Some((0, [0, 4, 0, 6, 0]))),
    ("two-closures-one-site", Some((0, [0, 6, 4, 5, 0]))),
    ("tail-into-indirect-callee", Some((0, [0, 10, 7, 6, 1]))),
    ("capturing-closure-callee", Some((0, [0, 2, 5, 4, 0]))),
    ("two-widths-in-callees", Some((0, [0, 21, 6, 7, 0]))),
    ("over-application-if", Some((0, [0, 1, 2, 5, 0]))),
    ("capturing-if-closure", Some((0, [0, 5, 2, 4, 0]))),
    ("applied-literal-lambdas", Some((0, [0, 9, 2, 6, 0]))),
];

/// A verdict's slot in the histogram `[Accepted, Shape, Pairing, Walk, NotCovered]`; the kernel's refusal has none (a
/// mutant the walk lets through that the kernel then refuses would be a finding).
fn kind_of(v: &Verdict) -> usize {
    use crate::gate::Layer;
    match v {
        Verdict::Accepted => 0,
        Verdict::Rejected(Layer::Shape, _) => 1,
        Verdict::Rejected(Layer::Pairing, _) => 2,
        Verdict::Rejected(Layer::Walk, _) => 3,
        Verdict::NotCovered(_) => 4,
        other => panic!("a mutant reached the kernel: {other:?}"),
    }
}

/// `code` with its `n`th instruction (pre-order) that `is` accepts replaced by `f` of it.
fn edit_nth(code: &[Ins], is: &dyn Fn(&Ins) -> bool, n: usize, f: &dyn Fn(&Ins) -> Ins, seen: &mut usize) -> Vec<Ins> {
    code.iter()
        .map(|i| {
            if is(i) {
                *seen += 1;
                if *seen - 1 == n {
                    return f(i);
                }
            }
            match i {
                Ins::If(t, e) => {
                    let t = edit_nth(t, is, n, f, seen);
                    Ins::If(t, edit_nth(e, is, n, f, seen))
                }
                other => other.clone(),
            }
        })
        .collect()
}

/// The p1 spike's break attempts on the real tables: per record in turn, each `CallIndirect` retargeted to every other table
/// and to one past the list, each `Call` to every other position, all `CallIndirect`s at once to table 0, add to sub, a
/// constant plus one, `if` arms swapped. The unmutated module is `Accepted`, one past the list is `Rejected(Shape)`, and each
/// fixture's histogram `[Accepted, Shape, Pairing, Walk, NotCovered]` over its mutants is the one the pre-p1 build gave (p1
/// prunes the handler's arm and must move no verdict or layer, spec D1a). An edit that changes nothing is skipped (a `Call`
/// to its own target; every `CallIndirect` to table 0 when there is one table), so a mutant is never `Accepted` for being one.
#[test]
fn call_indirect_mutants_keep_their_layers() {
    use crate::jit::compile::try_compile;
    use crate::jit::compile::CompiledFragment;
    use crate::testing::ins_mutate::{mutate, with_record};
    use tatic_wasm::machine::{visit_ins, Entry};
    let is_ci = |i: &Ins| matches!(i, Ins::CallIndirect(_));
    let is_call = |i: &Ins| matches!(i, Ins::Call(_));
    let mut families = [0usize; 7];
    let mut compiled = 0;
    let mut got = vec![];
    for (name, src) in BREAK_FIXTURES {
        let build = || {
            let mut s = TermStore::new();
            let h = source(&mut s, src);
            try_compile(&s, h).map(|frag| (s, h, frag))
        };
        let Some((s, h, frag)) = build() else {
            got.push((*name, None));
            continue;
        };
        compiled += 1;
        let (ntables, records): (usize, Vec<(usize, Vec<Ins>)>) =
            (frag.tables.len(), frag.records().iter().enumerate().filter_map(|(p, r)| r.map(|e| (p, e.code.clone()))).collect());
        let base = gate_big(s, h, frag);
        let mut hist = [0usize; 5];
        let mut accepted = vec![];
        let mut run = |family: usize, what: String, edit: &dyn Fn(CompiledFragment) -> CompiledFragment, past: bool| {
            let (s, h, frag) = build().unwrap();
            let v = gate_big(s, h, edit(frag));
            let k = kind_of(&v);
            assert!(!past || k == 1, "{name}: {what}: one past the list is Rejected(Shape): {v:?}");
            hist[k] += 1;
            families[family] += 1;
            if k == 0 {
                accepted.push(what);
            }
        };
        for (pos, code) in &records {
            let sites: Vec<usize> = {
                let mut at = vec![];
                visit_ins(code, &mut |i| if let Ins::CallIndirect(t) = i { at.push(*t) });
                at
            };
            for (n, e) in sites.iter().enumerate() {
                for v in (0..=ntables).filter(|v| v != e) {
                    let past = v == ntables;
                    let edit = move |f| with_record(f, *pos, |en| Entry { code: edit_nth(&en.code, &is_ci, n, &|_| Ins::CallIndirect(v), &mut 0), ..en });
                    run(if past { 1 } else { 0 }, format!("pos {pos} ci#{n} table {e} -> {v}"), &edit, past);
                }
            }
            let targets: Vec<usize> = {
                let mut at = vec![];
                visit_ins(code, &mut |i| if let Ins::Call(j) = i { at.push(*j) });
                at
            };
            for (n, was) in targets.iter().enumerate() {
                for j in records.iter().map(|(p, _)| *p).filter(|j| j != pos && j != was) {
                    let edit = move |f| with_record(f, *pos, |en| Entry { code: edit_nth(&en.code, &is_call, n, &|_| Ins::Call(j), &mut 0), ..en });
                    run(2, format!("pos {pos} call#{n} -> Call({j})"), &edit, false);
                }
            }
            let edits: [(usize, &str, Box<dyn Fn(&Ins) -> Option<Ins>>); 3] = [
                (4, "add->sub", Box::new(|i| matches!(i, Ins::Row { name: "add", .. }).then_some(Ins::row("sub")))),
                (5, "const+1", Box::new(|i| if let Ins::Row { name: "const", operand } = i { Some(Ins::konst(operand + 1)) } else { None })),
                (6, "swap if arms", Box::new(|i| if let Ins::If(t, e) = i { Some(Ins::If(e.clone(), t.clone())) } else { None })),
            ];
            for (family, what, f) in &edits {
                let m = mutate(code, &**f);
                if m != *code {
                    run(*family, format!("pos {pos} {what}"), &move |fr| with_record(fr, *pos, |en| Entry { code: m.clone(), ..en }), false);
                }
            }
        }
        if ntables > 1 {
            let all0 = |f| rewrite_code(f, &|code| code.iter_mut().for_each(|i| if let Ins::CallIndirect(t) = i { *t = 0 }));
            run(3, "every call_indirect -> table 0".into(), &all0, false);
        }
        assert!(accepted.is_empty(), "{name}: mutants that are Accepted: {accepted:?}");
        got.push((*name, Some((kind_of(&base), hist))));
    }
    assert_eq!(got, BREAK_BASELINE, "per fixture: the unmutated verdict's slot and the mutants' histogram");
    assert!(compiled >= 6, "{compiled} fixtures compile");
    assert!(families.iter().all(|k| *k > 0), "each family has a hit: {families:?}");
}

/// One lambda literal at two occurrences (a hash-consed term, two positions), each holding a nested lambda.
const SHARED_TWICE: &str =
    "(lam (x) (add ((lam (a) (let (g (lam (b) (add b 1))) (g a))) x) ((lam (a) (let (g (lam (b) (add b 1))) (g a))) x)))";

/// The positions of `frag` whose record calls another position (`Ins::Call`), ascending.
fn calling_positions(frag: &crate::jit::compile::CompiledFragment) -> Vec<usize> {
    let mut out = vec![];
    for (p, r) in frag.records().iter().enumerate() {
        let mut calls = false;
        if let Some(r) = r {
            tatic_wasm::machine::visit_ins(&r.code, &mut |i| calls |= matches!(i, Ins::Call(_)));
        }
        if calls {
            out.push(p);
        }
    }
    out
}

/// The gate numbers the occurrences, the compiler registers them at its numbers, and the pairing compares each position's
/// calls with the term's: two occurrences of one literal are two positions, so exchanging their records is seen.
#[test]
fn a_registry_with_two_occurrences_exchanged_is_not_accepted() {
    use crate::jit::compile::Item;
    let (s, h, frag) = lowered_with(SHARED_TWICE, checked);
    let shown = format!("{:?}", frag.module);
    let calling = calling_positions(&frag);
    assert!(frag.entry_pos >= 4 && calling.len() >= 2, "the literal is shared into one position in {shown}");
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "the unmutated module: {shown}");
    let (s, h, mut frag) = lowered_with(SHARED_TWICE, checked);
    let at = |f: &crate::jit::compile::CompiledFragment, p: usize| f.module.iter().position(|i| matches!(i, Item::Func { pos, .. } if *pos == p)).unwrap();
    let (i, j) = (at(&frag, calling[0]), at(&frag, calling[1]));
    let (a, b) = match (&frag.module[i], &frag.module[j]) {
        (Item::Func { entry: a, .. }, Item::Func { entry: b, .. }) => (a.clone(), b.clone()),
        _ => unreachable!(),
    };
    if let Item::Func { entry, .. } = &mut frag.module[i] {
        *entry = b;
    }
    if let Item::Func { entry, .. } = &mut frag.module[j] {
        *entry = a;
    }
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, _)), "{v:?} for {shown}");
}

/// `apply`'s one site is called with two lambdas (`inc` and a lambda that calls `apply`): the class merges them, the
/// lambda is a member of its own call's class, and the gate declines the cycle through it.
const CYCLE: &str = "(lam (x) (let (apply (lam (f y) (f y))) (let (inc (lam (a) (add a 1))) (apply (lam (b) (apply inc b)) x))))";

#[test]
fn the_cycle_control_merges_two_lambdas_and_the_gate_declines_it() {
    let mut s = TermStore::new();
    let h = source(&mut s, CYCLE);
    let reach = closures(&s, h).expect("the gate reads the cycle control");
    let two: Vec<_> = reach.sites.iter().flatten().filter(|d| d.members.len() == 2).collect();
    assert_eq!(two.len(), 1, "exactly one class of two lambdas: {:?}", reach.sites);
    assert_eq!(two[0].width, 2, "a one-argument call: {:?}", reach.sites);
    let (s, h, frag) = lowered_with(CYCLE, checked);
    let shown = format!("{:?}", frag.tables);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::NotCovered(m) if m.contains("cycle")), "{v:?} for {shown}");
}

/// A nested call `(f (g x) (h x))` whose second argument holds a closure call: hop and site ordinals agree with the
/// lowering (one `call_indirect` per hop, the second argument's between the two hops).
#[test]
fn a_nested_call_with_a_call_in_its_second_argument_is_paired() {
    let src = "(lam (x) (let (g (lam (a) (add a 1))) (let (h (lam (a) (mul a 2))) (let (k (lam (f) (f (g x) (h x)))) (k (lam (a) (if (lt 0 a) (lam (b) (add a b)) (lam (b) (sub a b)))))))))";
    let (s, h, frag) = lowered_with(src, checked);
    let shown = format!("{:?}", frag.module);
    assert!(super::gate::nests(&s, h), "{shown}");
    let mut calls = 0;
    frag.records().iter().flatten().for_each(|r| tatic_wasm::machine::visit_ins(&r.code, &mut |i| calls += matches!(i, Ins::CallIndirect(_)) as usize));
    assert_eq!(calls, 5, "`k`'s own call, then `g`, hop 1, `h` and hop 2 of `f` in `k`: {shown}");
    let v = gate_big(s, h, frag);
    assert_eq!(v, Verdict::Accepted, "{shown}");
}

/// A closure that calls itself through a parameter: its own position is in its class.
#[test]
fn a_class_that_holds_its_own_owner_is_paired() {
    let src = "(lam (x) (let (f (lam (g y) (if (lt y 1) 0 (g g (sub y 1))))) (f f x)))";
    let base = || lowered_with(src, checked);
    let (s, h, frag) = base();
    let shown = format!("{:?} {:?}", frag.tables, frag.module);
    let own: Vec<usize> = frag
        .records()
        .iter()
        .enumerate()
        .filter(|(p, r)| r.is_some_and(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer) && frag.tables.iter().any(|d| d.members.contains(p)))
        .map(|(p, _)| p)
        .collect();
    assert!(!own.is_empty(), "no Pointer record in a table: {shown}");
    let v = gate_big(s, h, frag);
    assert_eq!(v, Verdict::Accepted, "{shown}");
    let (s, h, mut dropped) = base();
    dropped.tables.iter_mut().for_each(|d| d.members.retain(|m| !own.contains(m)));
    let v = gate_big(s, h, dropped);
    assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, _)), "{v:?} for {shown}");
}

/// Two sites of one width with different classes (`d1` and `d2` each called once) are two tables, and a member dropped
/// from either is `Rejected(Pairing)`: the class is the site's, not the width's.
#[test]
fn a_member_dropped_at_one_of_two_sites_is_rejected() {
    use crate::gate::Layer;
    let src = "((lam (d1 d2) (add (d1 1) (d2 2))) (lam (a) (add a 1)) (lam (a) (mul a 2)))";
    let base = || lowered_with(src, checked);
    let (s, h, frag) = base();
    let shown = format!("{:?}", frag.tables);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{shown}");
    let (_, _, frag) = base();
    let width2: Vec<usize> = (0..frag.tables.len()).filter(|&t| frag.tables[t].width == 2).collect();
    assert!(width2.len() >= 2 && width2.iter().all(|&t| frag.tables[t].members.len() == 1), "two one-member tables of width 2: {shown}");
    for &t in &width2 {
        let (s, h, mut bad) = base();
        bad.tables[t].members.clear();
        let v = gate_big(s, h, bad);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "table {t} emptied: {v:?} for {shown}");
    }
    // a site that calls two lambdas holds both: dropping either member is refused
    let two = "(lam (x) (let (f (lam (g y) (g y 1))) (add (f (lam (a b) (add a b)) x) (f (lam (a b) (sub a b)) 3))))";
    let base = || lowered_with(two, checked);
    let (s, h, frag) = base();
    let shown = format!("{:?}", frag.tables);
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{shown}");
    let (_, _, frag) = base();
    let t = frag.tables.iter().position(|d| d.members.len() == 2).unwrap_or_else(|| panic!("a two-member table in {shown}"));
    for drop in 0..2 {
        let (s, h, mut bad) = base();
        bad.tables[t].members.remove(drop);
        let v = gate_big(s, h, bad);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "member {drop} dropped: {v:?} for {shown}");
    }
}

/// `f` holds a closure that calls through its own `g`; no table is shared by width any more, so the closure inside a
/// closure is acyclic by its class (it was `NotCovered` when every arity-1 call could reach every arity-1 closure).
#[test]
fn a_closure_inside_a_closure_is_acyclic_by_its_class() {
    let (s, h, frag) = super::gate::uncompiled("(lam (x) (let (f (lam (y) (let (g (lam (z) (add z 1))) (g 1)))) (f 5)))");
    let shown = format!("{:?}", frag.module);
    let v = gate_big(s, h, frag);
    assert_eq!(v, Verdict::Accepted, "{shown}");
}

/// A text slot ahead of the records shifts every position: the registry no longer equals the gate's numbering, so the
/// pairing would be of the wrong sources and the gate refuses it.
#[test]
fn a_text_slot_beside_a_closure_call_is_rejected() {
    use crate::jit::compile::Item;
    let (s0, h0, f0) = super::gate::compiled(&crate::support::samples::twice);
    assert_eq!(gate_big(s0, h0, f0), Verdict::Accepted, "twice, before the slot");
    let (s, h, mut frag) = super::gate::compiled(&crate::support::samples::twice);
    frag.module.insert(0, Item::Text("(; a text slot ;)".into()));
    frag.entry_pos += 1;
    for item in &mut frag.module[1..] {
        if let Item::Func { pos, .. } = item {
            *pos += 1;
        }
    }
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, _)), "{v:?}");
}

/// Installation reads the gate's verdict alone (`JitEngine::prove_install`): a `Rejected` term is a compiler bug and caches
/// `FailedVerification` (the If-swap mutant of `straight_line`, which the gate rejects, not skips).
#[test]
fn a_rejected_term_counts_as_a_verification_failure() {
    use crate::jit::CacheEntry;
    let (s, h, frag) = compiled(&crate::support::samples::straight_line);
    let code = frag.entry().code.clone();
    let swapped = crate::testing::ins_mutate::mutate(&code, &|i| match i {
        Ins::If(t, e) => Some(Ins::If(e.clone(), t.clone())),
        _ => None,
    });
    assert_ne!(swapped, code);
    let frag = crate::testing::ins_mutate::with_entry(frag, |e| tatic_wasm::machine::Entry { code: swapped, ..e });
    let r = big(move || JitEngine::prove_install(&s, h, &frag, crate::verify::typing::well_typed(&s, h, frag.arity).unwrap()));
    assert!(matches!(r, Err(CacheEntry::FailedVerification)), "{:?}", r.map_err(|_| "another entry"));
}

/// The inconsistently called shapes whose second arity is a dead over-application (a one-argument closure called with
/// two behind a literal false): the pipeline folds that site away, so the gate's reading of it is pinned on the
/// source's own fragment (their verdicts are `Accepted` in `baseline.rs#VERDICTS`).
#[test]
fn dead_over_application_sites_are_accepted_from_the_source() {
    use crate::testing::test_corpus as tc;
    let rows: [(&str, fn(&mut TermStore) -> crate::lang::term::Hash); 3] = [
        ("inconsistent_arity_under_applying_instance", tc::inconsistent_arity_under_applying_instance),
        ("inconsistent_arity_loop_carried_parameter_loop", |s| crate::support::samples::inconsistent_arity_loop_carried_parameter_loop(s, 10)),
        ("inconsistent_arity_iterate", tc::inconsistent_arity_iterate),
    ];
    for (name, b) in rows {
        let (s, h, frag) = super::gate::unspecialised(&b);
        assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{name}");
    }
}

/// A term the gate does not cover, here over its work budget, caches `NoUniversalProof`, so it runs interpreted.
#[test]
fn a_term_over_the_budget_maps_to_no_universal_proof() {
    use crate::jit::CacheEntry;
    let (s, h, frag) = compiled(&|s| crate::testing::test_corpus::doubling(s, 13));
    let r = big(move || JitEngine::prove_install(&s, h, &frag, crate::verify::typing::well_typed(&s, h, frag.arity).unwrap()));
    assert!(matches!(r, Err(CacheEntry::NoUniversalProof)), "{:?}", r.map_err(|_| "another entry"));
}

/// Open entries, built in the store by hand (the parser takes only closed terms): a free variable as an operand, as a call
/// head, as a bare value, passed to a known lambda and inside a nested lambda that captures it.
fn open_entries(s: &mut TermStore) -> Vec<(&'static str, crate::lang::term::Hash)> {
    use crate::lang::term::PrimOp;
    let (x, v1, v0) = (s.var(0), s.var(1), s.var(0));
    let operand = s.prim(PrimOp::Add, x, v1);
    let operand = s.abs(operand); // (lam (x) (add x <free>))
    let call = s.app(v1, x);
    let head = s.abs(call); // (lam (x) (<free> x))
    let bare = v0; // `<free>`, arity 0
    let id_body = s.var(0);
    let id = s.abs(id_body);
    let known = s.app(id, v0); // `((lam (c) c) <free>)`, arity 0
    let (y, v2) = (s.var(0), s.var(2));
    let inner = s.prim(PrimOp::Add, y, v2);
    let inner = s.abs(inner);
    let nested = s.abs(inner); // (lam (x) (lam (y) (add y <free>)))
    vec![
        ("a free variable as an operand", operand),
        ("a free variable as a call head", head),
        ("a free variable as the bare value", bare),
        ("a free variable passed to a known lambda", known),
        ("a free variable captured by a nested lambda", nested),
    ]
}

/// The entry is called on `Int`s by the engine, with no environment, so a free variable of the entry has no value
/// (`eval`: `UnboundVariable`) and nothing in the reading marks its environment slot. The reading takes only a closed
/// entry; the compiler declines an open one too (`Decline::Outside`), but the gate's reading does not lean on that.
#[test]
fn an_open_entry_is_not_read() {
    let mut s = TermStore::new();
    for (what, h) in open_entries(&mut s) {
        assert!(closures(&s, h).is_none(), "{what}: the reading takes an open entry");
        assert!(crate::gate::reach::positions(&s, h).is_none(), "{what}: the positions are numbered for an open entry");
        assert!(matches!(crate::jit::compile::try_compile_why(&s, h), Err(crate::jit::compile::Decline::Outside)), "{what}");
    }
    // the same shapes closed are read
    for src in ["(lam (x) (add x 1))", "(lam (x) (let (f (lam (a) (add a x))) (f 2)))", "(lam (x) (lam (y) (add y x)))"] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        assert!(closures(&s, h).is_some(), "{src}: a closed entry is not read");
    }
}

/// A module forged for an open entry: the checked module of the closed `twin`, its entry's registry source replaced by the
/// open term `open_in` (a closed `(lam (v) <open>)`: the open entry is the lambda's body, `v` its free variable `Var(1)`
/// or deeper). The compiler cannot produce a module for an open term, so this is the only way one reaches `gate`.
fn forged_for_open_entry(twin: &str, open_in: &str) -> (TermStore, crate::lang::term::Hash, crate::jit::compile::CompiledFragment) {
    use crate::jit::compile::Item;
    let (mut s, _, mut frag) = lowered_with(twin, checked);
    let outer = source(&mut s, open_in);
    let crate::lang::term::Term::Abs(open) = s.resolve(outer) else { panic!("{open_in}: not a lambda") };
    let open = *open;
    let entry_pos = frag.entry_pos;
    let mut hit = false;
    for item in &mut frag.module {
        if let Item::Func { pos, source, .. } = item
            && *pos == entry_pos
        {
            *source = Some(open);
            hit = true;
        }
    }
    assert!(hit, "{twin}: no entry function in {:?}", frag.module);
    (s, open, frag)
}

/// The gate never accepts a module forged for an open entry (a free variable in the body, as a call head, in a capture and
/// under a `Rec`): its source is not the term the code was built from, and no walk, pairing or width check can pass it.
/// Pins the verdict, not the layer that gives it. Each twin is first `Accepted` as itself, so the verdict is the forged
/// source's.
#[test]
fn a_module_forged_for_an_open_entry_is_never_accepted() {
    let cases = [
        ("a free variable in the body", "(lam (x) (add x 1))", "(lam (v) (lam (x) (add x v)))"),
        ("a free variable as a call head", "(lam (x) (let (f (lam (a) (add a 1))) (f x)))", "(lam (v) (lam (x) (v x)))"),
        (
            "a free variable in a capture",
            "(lam (x) (let (f (lam (a) (add a x))) (f 2)))",
            "(lam (v) (lam (x) (let (f (lam (a) (add a v))) (f 2))))",
        ),
        (
            "a free variable under a rec",
            "(rec f (n) (if (lt n 1) 7 (f (sub n 1))))",
            "(lam (v) (rec f (n) (if (lt n 1) v (f (sub n 1)))))",
        ),
    ];
    for (what, twin, open_in) in cases {
        let (s, h, frag) = lowered_with(twin, checked);
        assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{what}: the twin {twin} unforged");
        let (s, open, frag) = forged_for_open_entry(twin, open_in);
        let v = gate_big(s, open, frag);
        assert!(!matches!(v, Verdict::Accepted), "{what}: a forged module for the open entry {open_in} is accepted");
    }
}
