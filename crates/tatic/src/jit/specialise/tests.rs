use crate::testing::op;
use super::*;
use crate::verify::spec_check::check;

fn corpus(name: &str) -> (TermStore, Hash) {
    let (_, s, h) = crate::support::samples::corpus().into_iter().find(|(n, ..)| *n == name).unwrap();
    (s, h)
}

/// Specialises `h` and requires the checker to accept the result.
fn specialise_checked(s: &TermStore, h: Hash, laws: &Laws) -> Specialised {
    let sp = specialise(s, h, laws);
    assert_eq!(check(s, h, &sp.trace, sp.term, laws), Ok(()), "the checker rejected the specialiser's own trace");
    sp
}

#[test]
fn a_known_partial_application_becomes_plain_arithmetic() {
    // caller (add acc) n  ->  acc + n, in four steps: add acc, then
    // the two-argument caller spine, then (\y. acc + y) n.
    let (s, h) = corpus("partial_application_loop");
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(sp.trace.len(), 4, "{:?}", sp.trace);
    // rec f n acc = if n <= 0 then acc else f (n-1) (acc+n):
    // acc = Var(0), n = Var(1), f = Var(2).
    let mut w = TermStore::new();
    let (acc, n, f, zero, one) = (w.var(0), w.var(1), w.var(2), w.lit(0), w.lit(1));
    let cond = w.prim(op("le"), n, zero);
    let nm1 = w.prim(op("sub"), n, one);
    let sum = w.prim(op("add"), acc, n);
    let call = w.app2(f, nm1, sum);
    let body = w.if_(cond, acc, call);
    let inner = w.abs(body);
    let outer = w.abs(inner);
    assert_eq!(sp.term, w.rec(outer));
}

#[test]
fn a_parameter_used_exponentially_often_through_sharing_is_counted_without_overflow() {
    // \x. (\g. t70) (\y. y + x), where t0 = g 1 and t(i+1) = t(i) + t(i):
    // 71 nodes, but g occurs 2^70 times as a tree, past usize.
    let mut s = TermStore::new();
    let (g, one) = (s.var(0), s.lit(1));
    let mut t = s.app(g, one);
    for _ in 0..70 {
        t = s.prim(op("add"), t, t);
    }
    let lam = s.abs(t);
    let (y, x) = (s.var(0), s.var(1));
    let arg_body = s.prim(op("add"), y, x);
    let arg = s.abs(arg_body);
    let redex = s.app(lam, arg);
    let h = s.abs(redex);
    // A capturing closure used more than once is left alone.
    assert!(specialise_checked(&s, h, &crate::verify::spec_check::Laws::default()).trace.is_empty());
}

#[test]
fn a_spine_is_reduced_whole_or_not_at_all() {
    // \z. (\x. \g. g x + g x) 5 (\y. y + z): 5 alone may be reduced, but
    // the capturing closure bound to g is used twice, so the spine is
    // left alone. Judging the inner spine `(\x. ..) 5` on its own, as
    // if it were maximal, would reduce it.
    let mut s = TermStore::new();
    let (g, x) = (s.var(0), s.var(1));
    let gx = s.app(g, x);
    let sum = s.prim(op("add"), gx, gx);
    let inner = s.abs(sum);
    let head = s.abs(inner);
    let five = s.lit(5);
    let (y, z) = (s.var(0), s.var(1));
    let arg_body = s.prim(op("add"), y, z);
    let arg = s.abs(arg_body);
    let spine = s.app2(head, five, arg);
    let h = s.abs(spine);
    assert!(specialise_checked(&s, h, &crate::verify::spec_check::Laws::default()).trace.is_empty());
}

#[test]
fn a_closure_created_and_called_at_once_is_reduced() {
    let (s, h) = corpus("capturing_closure_loop");
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(sp.trace.len(), 1, "{:?}", sp.trace);
    for args in [[0, 0], [1, 0], [5, 3], [100, -7]] {
        assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, &args), crate::lang::eval::apply_term(&s, h, &args), "args={args:?}");
    }
}

#[test]
fn a_rec_in_head_position_is_left_alone() {
    let (s, h) = corpus("closure_typed_loop_carried_parameter_loop");
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

/// `\x. (\g. rec f n. if n <= 0 then 0 else g n + f (n-1)) G`, where
/// `G` is `\y. y + x` (capturing) or `\y. y + 1` (closed). Under the
/// Rec's lambda: n = Var(0), f = Var(1), g = Var(2), x = Var(3).
fn loop_using(s: &mut TermStore, capturing: bool) -> Hash {
    let (v0, v1, v2, zero, one) = (s.var(0), s.var(1), s.var(2), s.lit(0), s.lit(1));
    let cond = s.prim(op("le"), v0, zero);
    let gn = s.app(v2, v0);
    let nm1 = s.prim(op("sub"), v0, one);
    let fn1 = s.app(v1, nm1);
    let sum = s.prim(op("add"), gn, fn1);
    let body = s.if_(cond, zero, sum);
    let abs = s.abs(body);
    let rec = s.rec(abs);
    let lam = s.abs(rec);
    let g_body = if capturing { s.prim(op("add"), v0, v1) } else { s.prim(op("add"), v0, one) };
    let g = s.abs(g_body);
    let redex = s.app(lam, g);
    s.abs(redex)
}

#[test]
fn a_capturing_closure_is_not_moved_into_a_loop_body() {
    let mut s = TermStore::new();
    let h = loop_using(&mut s, true);
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

#[test]
fn a_closed_closure_is_moved_into_a_loop_body() {
    // Substituting the closed `g` turns `g n` from App(Var, Var)
    // (non-reducible: the head is a variable) into App(Abs(y+1), n),
    // a fresh, policy-legal redex (the argument is a Var) that the next
    // outer-loop pass reduces to `n+1`. Two steps, not one: the
    // checker (an independent implementation) accepts the full
    // 2-step trace via `specialise_checked` above, so this is a real
    // cascading reduction, not a bug.
    let mut s = TermStore::new();
    let h = loop_using(&mut s, false);
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(sp.trace.len(), 2, "{:?}", sp.trace);
}

#[test]
fn a_non_value_argument_is_not_substituted() {
    // (\x. x + x) (1 / 0): substituting would evaluate the error twice
    // (harmless) but also, in general, change evaluation order. βv
    // never reduces it.
    let mut s = TermStore::new();
    let (v0, zero, one) = (s.var(0), s.lit(0), s.lit(1));
    let body = s.prim(op("add"), v0, v0);
    let lam = s.abs(body);
    let div = s.prim(op("div"), one, zero);
    let h = s.app(lam, div);
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(sp.trace.is_empty());
}

#[test]
fn a_divergent_term_stops_at_the_step_limit() {
    // (\x. x x) (\x. x x) reduces to itself, forever.
    let mut s = TermStore::new();
    let v0 = s.var(0);
    let xx = s.app(v0, v0);
    let w = s.abs(xx);
    let omega = s.app(w, w);
    let sp = specialise_checked(&s, omega, &crate::verify::spec_check::Laws::default());
    assert_eq!(sp.trace.len(), MAX_STEPS);
    assert_eq!(sp.term, omega);
}

#[test]
fn an_oversized_source_gets_the_empty_trace() {
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::oversized_source_with_a_shrinking_step(&mut s);
    assert_eq!(check(&s, h, &[], h, &crate::verify::spec_check::Laws::default()).unwrap_err().reason, "source term larger than MAX_NODES");
    let sp = specialise(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

#[test]
fn an_open_source_gets_the_empty_trace() {
    // \n. if n == 777 then (\x. 0) v5 else 1: v5 is unbound, so the
    // redex is not βv and `eval` fails at n = 777.
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::open_redex_probe(&mut s);
    let sp = specialise(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

#[test]
fn every_corpus_term_specialises_to_something_the_checker_accepts_and_that_evaluates_the_same() {
    for (name, s, h) in crate::support::samples::corpus() {
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        let arity = crate::jit::shape::peel(&s, h).map_or(0, |(k, ..)| k);
        for x in [0i64, 1, 2, 5, -3] {
            let args = vec![x; arity];
            assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, &args), crate::lang::eval::apply_term(&s, h, &args), "{name} args={args:?}");
        }
    }
}

/// Expands `base`'s `Rec`s, requires the reverse trace to be `Eta` steps that check back to `base`, the entry's arity to
/// be unchanged, and `well_typed` to answer the same on the result as on `base`.
fn expanded_checked(s: &TermStore, base: Hash) -> Specialised {
    let c = expand_recs(s, base).expect("a `Rec` is expanded");
    assert_eq!(check(&c.store, c.term, &c.trace, base, &crate::verify::spec_check::Laws::default()), Ok(()), "the checker rejected the expansion's own trace");
    assert!(c.trace.iter().all(|t| t.kind == Kind::Eta), "{:?}", c.trace);
    // The full path: the bare `peel` here is this module's own.
    let arity = crate::jit::shape::peel(s, base).map(|p| p.0);
    assert_eq!(crate::jit::shape::peel(&c.store, c.term).map(|p| p.0), arity, "the entry's arity changed");
    let k = arity.unwrap_or(0);
    let typed = |st: &TermStore, h| crate::verify::typing::well_typed(st, h, k).is_some();
    assert_eq!(typed(&c.store, c.term), typed(s, base), "typing differs on the expanded term");
    c
}

fn parsed(src: &str) -> (TermStore, Hash) {
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, src).expect("parses");
    (s, h)
}

#[test]
fn expand_recs_declines_an_open_base() {
    // \x. R2 v: an under-application, expanded when `v` is `x` and declined when it is the free `v9`
    let (mut s, r) = parsed(&crate::testing::test_corpus::expand_shorthand("R2"));
    for (v, open) in [(0, false), (9, true)] {
        let v = s.var(v);
        let call = s.app(r, v);
        let h = s.abs(call);
        assert_eq!(expand_recs(&s, h).is_none(), open);
    }
}

/// A bare `Rec` that is a lambda's body: the expansion's binders join the lambda's chain, the entry's included, so
/// the rewritten entry takes them too (`\u. R2` becomes `\u x1 x2. R2 x1 x2`).
#[test]
fn expand_recs_lets_a_lambda_take_the_binders_of_the_rec_it_returns() {
    let (s, h) = parsed(&crate::testing::test_corpus::expand_shorthand("(lam (u) R2)"));
    let c = expand_recs(&s, h).expect("a `Rec` is expanded");
    assert_eq!(check(&c.store, c.term, &c.trace, h, &crate::verify::spec_check::Laws::default()), Ok(()));
    assert_eq!(crate::jit::shape::peel(&s, h).map(|p| p.0), Some(1));
    assert_eq!(crate::jit::shape::peel(&c.store, c.term).map(|p| p.0), Some(3));
    for args in [[9, 3, 1], [0, 0, 5]] {
        assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, &args), crate::lang::eval::apply_term(&s, h, &args));
    }
}

fn eta_count(c: &Specialised) -> usize {
    c.trace.iter().filter(|t| t.kind == Kind::Eta).count()
}

#[test]
fn expand_recs_expands_every_rec_under_application() {
    for (name, src, etas) in crate::testing::test_corpus::rec_expansions() {
        let (s, h) = parsed(&src);
        let c = expanded_checked(&s, h);
        assert_eq!(eta_count(&c), etas, "{name}: {:?}", c.trace);
        let args: &[i64] = if crate::jit::shape::peel(&s, h).is_some() { &[3] } else { &[] };
        assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, args), crate::lang::eval::apply_term(&s, h, args), "{name}");
    }
}

#[test]
fn expand_recs_expands_one_rec_under_two_lambda_depths() {
    let src = crate::testing::test_corpus::expand_shorthand;
    // R2 is closed: the expansions at depth 0 and under `\u` are one eta redex, one `Eta` step
    let (s, h) = parsed(&src("(lam (p) (add (let (h (R2 3)) (h 1)) (let (g (lam (u) (let (k (R2 4)) (k u)))) (g 5))))"));
    let c = expanded_checked(&s, h);
    assert_eq!(eta_count(&c), 1, "{:?}", c.trace);
    // a `Rec` that mentions the outer `z` is a different term at each depth (its `Var` indices differ): two steps
    let rz = "(rec f (n acc) (if (le n 0) (add acc z) (f (sub n 1) (mul n acc))))";
    let (s, h) = parsed(&format!("(lam (z) (add (let (h ({rz} 3)) (h 1)) (let (g (lam (u) (let (k ({rz} 4)) (k u)))) (g 5))))"));
    let c = expanded_checked(&s, h);
    assert_eq!(eta_count(&c), 2, "{:?}", c.trace);
    for args in [[2], [7]] {
        assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, &args), crate::lang::eval::apply_term(&s, h, &args));
    }
}

#[test]
fn expand_recs_orders_nested_eta_steps_outermost_first() {
    // an expansion inside another's `R`: the outer redex still holds the inner wrapper, so the inner step must follow it
    for (name, src, etas) in crate::testing::test_corpus::rec_expansions() {
        if etas < 2 {
            continue;
        }
        let (s, h) = parsed(&src);
        let c = expanded_checked(&s, h);
        let first = c.trace.iter().position(|t| t.kind == Kind::Eta).unwrap();
        let mut trace = c.trace.clone();
        trace[first..].reverse();
        assert!(check(&c.store, c.term, &trace, h, &crate::verify::spec_check::Laws::default()).is_err(), "{name}: the checker accepted the `Eta` steps innermost first");
    }
}

#[test]
fn expand_recs_orders_eta_steps_by_containment_not_by_build_order() {
    // `q` mentions `z`, so its expansion inside `f`'s is lifted in `f`'s redex; five binders deeper the same expansion
    // is that lifted term. Whichever is built last, the step for `f`'s redex must come before it.
    let q = "(rec q (a b) (if (le a 0) (add b z) (q (sub a 1) b)))";
    let a = format!("(let (h ((rec f (n acc) (if (le n 0) (let (k ({q} n)) (k acc)) (f (sub n 1) acc))) 3)) (h 1))");
    let b = format!("((lam (p1 p2 p3 p4 p5) (let (k ({q} p1)) (k p2))) 1 2 3 4 5)");
    for src in [format!("(lam (z) (add {a} {b}))"), format!("(lam (z) (add {b} {a}))")] {
        let (s, h) = parsed(&src);
        // not `expanded_checked`: it counts distinct `Rec`s, and the lift makes two of the base's `q`s one term
        let c = expand_recs(&s, h).expect("a `Rec` is expanded");
        assert_eq!(check(&c.store, c.term, &c.trace, h, &crate::verify::spec_check::Laws::default()), Ok(()), "{src}");
        assert_eq!(eta_count(&c), 3, "{src}");
        for args in [[2], [7]] {
            assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, &args), crate::lang::eval::apply_term(&s, h, &args));
        }
    }
}

#[test]
fn expand_recs_leaves_what_is_not_an_under_application() {
    for src in [
        // no `Rec` at all: a lambda's chain is the reading's to count
        "((let (f (lam (a b) (add a b))) (lam (g) (add (f 1 2) (g 3 4)))) (lam (a b) (add a b)))",
        // the entry rec itself
        "R2",
        // saturated
        "(lam (z) (R2 z 4))",
        // one binder: never expanded
        "(let (h (rec f (n) (if (le n 0) 0 (f (sub n 1))))) (h 3))",
    ] {
        let (s, h) = parsed(&crate::testing::test_corpus::expand_shorthand(src));
        assert!(expand_recs(&s, h).is_none(), "{src}");
    }
}

#[test]
fn expand_recs_keeps_a_base_identity_redex_over_a_rec_partial_application() {
    let src = crate::testing::test_corpus::expand_shorthand;
    let (s, h) = parsed(&src("(lam (n) (let (g (let (k (R2 (add n 1))) k)) (g 9)))"));
    assert_eq!(eta_count(&expanded_checked(&s, h)), 1);
    let (s, h) = parsed(&src("(let (k R2) k)"));
    assert_eq!(eta_count(&expanded_checked(&s, h)), 1);
}

#[test]
fn expand_recs_declines_a_base_that_holds_an_expansions_eta_redex() {
    let src = crate::testing::test_corpus::expand_shorthand;
    // `\a b. R2 a b` is the redex the expansion of the bare `R2` makes: contracting it too misses the base
    let (s, h) = parsed(&src("(lam (p) (add (let (h (lam (a b) (R2 a b))) (h 1 2)) (let (h R2) (h 3 4))))"));
    assert!(expand_recs(&s, h).is_none());
    let (s, h) = parsed(&src("(lam (p) (add (let (h (lam (a b) (R2 b a))) (h 1 2)) (let (h R2) (h 3 4))))"));
    assert_eq!(eta_count(&expanded_checked(&s, h)), 1);
    // an eta shape and no expansion: nothing to do
    let (s, h) = parsed(&src("(lam (p) (let (h (lam (a b) (R2 a b))) (h 1 2)))"));
    assert!(expand_recs(&s, h).is_none());
    // the held redex is a link of a `Rec`'s chain
    let (s, h) = parsed(&src("(lam (p) (add ((rec g (a b c) (R2 b c)) 1 2 3) (let (h R2) (h 3 4))))"));
    assert!(expand_recs(&s, h).is_none());
    // the held redex's `Rec` has an under-application inside it: the base holds the redex with that one unexpanded, a
    // different term from the recorded redex, and the checker would still contract its rewritten form
    let f = src("(rec f (n acc) (if (le n 0) (let (k (R2 acc)) (k 2)) (f (sub n 1) (mul n acc))))");
    let (s, h) = parsed(&format!("(lam (p) (add (let (h (lam (a b) ({f} a b))) (h 1 2)) (let (h ({f} 3)) (h 1))))"));
    assert!(expand_recs(&s, h).is_none());
}

#[test]
fn expand_recs_output_is_typed_whenever_its_base_is() {
    use crate::testing::test_corpus as tc;
    let mut s = TermStore::new();
    let pap = tc::a_pap_of_a_self_recursive_combinator(&mut s);
    let mut rows = vec![(s, pap, 0)];
    for (name, src, _) in tc::rec_expansions() {
        if name == "k0_base_identity" || name == "k0_lambda_body" {
            let (s, h) = parsed(&src);
            rows.push((s, h, usize::from(name == "k0_base_identity")));
        }
    }
    assert_eq!(rows.len(), 3);
    for (s, h, arity) in rows {
        let c = expand_recs(&s, h).expect("expands");
        let typed = |st: &TermStore, t| crate::verify::typing::well_typed(st, t, arity).is_some();
        assert!(typed(&s, h), "the base is typable");
        assert!(typed(&c.store, c.term), "the expanded term is typable");
    }
}

#[test]
fn expand_recs_declines_expansions_past_the_step_cap() {
    // \x. P0 + .. + Pn, Pi = (\h. h 1) (Ri x) with Ri the rec `\a b. b + i`: each expansion is one `Eta`, so
    // MAX_STEPS of them certify and one more does not
    let term = |n: usize| {
        let sum = (0..n)
            .map(|i| format!("(let (h ((rec f (a b) (add b {i})) x)) (h 1))"))
            .reduce(|sum, p| format!("(add {sum} {p})"))
            .unwrap();
        parsed(&format!("(lam (x) {sum})"))
    };
    let (s, h) = term(MAX_STEPS);
    assert_eq!(expanded_checked(&s, h).trace.len(), MAX_STEPS);
    let (s, h) = term(MAX_STEPS + 1);
    assert!(size(&s, h) <= MAX_NODES, "the base is under the node cap, so the decline is the step cap's");
    assert!(expand_recs(&s, h).is_none());
    let _ = crate::jit::compile::compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default());
}

/// The node cap, on the base and on the result: a base over `MAX_NODES` is declined, and so is a base under it whose
/// expansion is over it. An expansion only adds nodes, so the result's cap alone would give the first answer too; the
/// base's test is what keeps the rebuild from walking a term of any size.
#[test]
fn expand_recs_declines_a_base_or_a_result_over_the_node_cap() {
    // \x. (0 + 1 + .. + n) + P, P one under-applied rec: each literal past the first adds two nodes, and the sum is
    // balanced, so shallow enough for the recursive passes
    fn sum(lo: usize, hi: usize) -> String {
        match hi - lo {
            1 => lo.to_string(),
            d => format!("(add {} {})", sum(lo, lo + d / 2), sum(lo + d / 2, hi)),
        }
    }
    let at = |n: usize| {
        let (s, h) = parsed(&format!("(lam (x) (add {} (let (h ((rec f (a b) (add b a)) x)) (h 1))))", sum(0, n + 1)));
        (size(&s, h), expand_recs(&s, h).map(|c| size(&c.store, c.term)))
    };
    let over = (MAX_NODES - at(1).0) / 2 + 2;
    let (base, out) = at(over);
    assert!(base > MAX_NODES && out.is_none(), "a base of {base} nodes, over the cap: {out:?}");
    let (base, out) = at(over - 1);
    assert!(base <= MAX_NODES && out.is_none(), "a base of {base} nodes, under the cap, whose expansion is over it: {out:?}");
    let (base, out) = at(over - 8);
    assert!(out.is_some_and(|n| base < n && n <= MAX_NODES), "a base of {base} nodes expands under the cap: {out:?}");
}

/// The trace as one letter per step: B (βv), E (η), D (distribute), F (fold), T (table).
fn kinds(trace: &[Step]) -> String {
    trace.iter().map(|t| match t.kind { Kind::BetaV => 'B', Kind::Eta => 'E', Kind::Dist => 'D', Kind::Fold => 'F', Kind::Table { .. } => 'T' }).collect()
}

/// `(source, its specialised form, the trace's kinds, the entry arity when the source is typed)`.
fn dist_rows() -> Vec<(&'static str, &'static str, &'static str, Option<usize>)> {
    vec![
        // the head is an `if` only after a βv step
        ("(lam (z w) ((lam (x) (if x (lam (y) (add y 1)) (lam (y) (sub y 1)))) z w))", "(lam (z w) (if z (add w 1) (sub w 1)))", "BDBB", Some(2)),
        // nested `if`s: the outer step first
        ("(lam (z w) ((if (lt z 0) (if (eq z 5) (lam (y) (add y 1)) (lam (y) (add y 2))) (lam (y) (add y 3))) w))",
         "(lam (z w) (if (lt z 0) (if (eq z 5) (add w 1) (add w 2)) (add w 3)))", "DDBBB", Some(2)),
        // If(c, J, J): one step for both arms
        ("(lam (z w) ((if (lt z 0) (if (eq z 1) (lam (y) y) (lam (y) (add y 1))) (if (eq z 1) (lam (y) y) (lam (y) (add y 1)))) w))",
         "(lam (z w) (if (lt z 0) (if (eq z 1) w (add w 1)) (if (eq z 1) w (add w 1))))", "DDBB", Some(2)),
        // inside a `Rec` body
        ("(rec f (n) (if (le n 0) n ((if (lt n 5) (lam (y) (f (sub y 1))) (lam (y) (f (sub y 2)))) n)))",
         "(rec f (n) (if (le n 0) n (if (lt n 5) (f (sub n 1)) (f (sub n 2)))))", "DBB", Some(1)),
        // variable arms: called parameters, so untyped
        ("(lam (f g x) ((if (lt x 0) f g) x))", "(lam (f g x) (if (lt x 0) (f x) (g x)))", "D", None),
    ]
}

#[test]
fn if_headed_calls_distribute_to_their_hand_built_forms() {
    for (src, want, steps, _) in dist_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        assert_eq!(sp.term, parsed(want).1, "{src}");
        assert_eq!(kinds(&sp.trace), steps, "{src}");
    }
}

#[test]
fn distributed_forms_are_typed_whenever_their_sources_are() {
    for (src, _, _, arity) in dist_rows() {
        let Some(arity) = arity else { continue };
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        assert!(crate::verify::typing::well_typed(&s, h, arity).is_some(), "the source is typed: {src}");
        assert!(crate::verify::typing::well_typed(&sp.store, sp.term, arity).is_some(), "the distributed form is typed: {src}");
    }
}

/// `distribute` on `h`'s outer spine (`h` = `(lam (z) spine)`), bypassing the search: the search is innermost first,
/// so it reduces these redexes before the outer spine, and only a direct call reaches the walk with them in place.
fn walk_outer(src: &str) -> (TermStore, Hash, Hash, Vec<Step>) {
    let (mut s, h) = parsed(src);
    let &Term::Abs(spine) = s.resolve(h) else { panic!("{src} is not a lambda") };
    let (head, args) = unwind(&s, spine);
    let mut trace = Vec::new();
    let out = distribute(&mut s, h, head, &args, &mut trace).expect("under the limits");
    (s, h, out, trace)
}

#[test]
fn the_walk_reads_each_redex_off_the_current_head() {
    let (f, g) = ("(lam (p q) (add p q))", "(lam (p q) (sub p q))");
    // the second argument holds the first's redex: the first step rewrites it there too
    let head = format!("(if (lt z 0) {f} {g})");
    let d = format!("(if (lt z 0) ({f} 7) ({g} 7))");
    let rows = [
        (format!("(lam (z) ({head} 7 ({head} 7)))"), format!("(lam (z) (if (lt z 0) ({f} 7 {d}) ({g} 7 {d})))"), "DD"),
        // an arm holds an equal copy of an earlier redex (a closed `J 7`, so its hash is the same under the binder)
        (format!("(lam (z) ((if (lt z 0) (if (lt 0 1) {f} {g}) (lam (y) (add y ((if (lt 0 1) {f} {g}) 7)))) 7))"),
         format!("(lam (z) (if (lt z 0) (if (lt 0 1) ({f} 7) ({g} 7)) ((lam (y) (add y (if (lt 0 1) ({f} 7) ({g} 7)))) 7)))"), "DD"),
    ];
    for (src, want, steps) in rows {
        let (s, h, out, trace) = walk_outer(&src);
        assert_eq!(kinds(&trace), steps, "{src}");
        assert_eq!(out, parsed(&want).1, "{src}");
        assert_eq!(check(&s, h, &trace, out, &crate::verify::spec_check::Laws::default()), Ok(()), "{src}");
    }
}

#[test]
fn a_trace_cut_at_max_steps_mid_spine_is_a_valid_prefix() {
    // MAX_STEPS - 1 βv redexes ahead of a two-argument if-headed call: the first argument's step is the last one the
    // budget allows, and the second argument stays on the new head
    let ahead = (0..MAX_STEPS - 1).map(|i| format!("((lam (x) (add x {i})) z)")).reduce(|a, b| format!("(add {a} {b})")).unwrap();
    let (f, g) = ("(lam (p q) (add p q))", "(lam (p q) (sub p q))");
    let (s, h) = parsed(&format!("(lam (z) (add {ahead} ((if (lt z 0) {f} {g}) 1 2)))"));
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(kinds(&sp.trace), format!("{}D", "B".repeat(MAX_STEPS - 1)));
    let reduced = (0..MAX_STEPS - 1).map(|i| format!("(add z {i})")).reduce(|a, b| format!("(add {a} {b})")).unwrap();
    assert_eq!(sp.term, parsed(&format!("(lam (z) (add {reduced} ((if (lt z 0) ({f} 1) ({g} 1)) 2)))")).1);
    assert!(crate::jit::compile::try_compile(&sp.store, sp.term).is_none(), "the term still holds an if-headed call");
}

#[test]
fn a_distributed_call_fails_and_answers_as_its_source_does() {
    use crate::lang::eval::apply_term;
    // (source, whether it fails): the condition fails before the argument would; the condition is no `Int`; the taken
    // arm is no function and the argument fails first; the taken arm is no function; and one that answers
    let rows = [
        ("(lam (p) ((if (div 1 0) (lam (y) y) (lam (y) (add y 1))) (mod 2 0)))", true),
        ("(lam (p) ((if (lam (x) x) (lam (y) y) (lam (y) (add y 1))) (div 2 0)))", true),
        ("(lam (p) ((if (lt 0 p) 5 (lam (y) y)) (div 2 0)))", true),
        ("(lam (p) ((if (lt 0 p) 5 (lam (y) y)) 7))", true),
        ("(lam (p) ((if (lt p 0) 5 (lam (y) (add y 1))) (add 3 4)))", false),
    ];
    for (src, fails) in rows {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        assert!(kinds(&sp.trace).contains('D'), "{src}");
        let (want, got) = (apply_term(&s, h, &[1]), apply_term(&sp.store, sp.term, &[1]));
        assert_eq!(want.is_err(), fails, "{src}: {want:?}");
        assert_eq!(got, want, "{src}");
    }
    // the first row's error is the condition's, the third's the argument's: both `DivisionError`, so tell the first
    // apart by a condition that fails another way
    let (s, h) = parsed("((if (lam (x) x) 5 6) (div 2 0))");
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(apply_term(&sp.store, sp.term, &[]), Err(crate::lang::eval::EvalError::TypeError));
    assert_eq!(apply_term(&s, h, &[]), Err(crate::lang::eval::EvalError::TypeError));
}

/// `(source, its folded form, the trace's kinds)`; every source is typed at arity 1.
fn fold_rows() -> Vec<(&'static str, &'static str, &'static str)> {
    vec![
        // a condition that is an operator on two literals: the condition first, then its `if`
        ("(lam (z) (if (lt 0 1) (add z 1) (sub z 1)))", "(lam (z) (add z 1))", "FF"),
        // an argument that becomes a literal and is then inlined
        ("(lam (z) ((lam (x) (add x z)) (mul 3 4)))", "(lam (z) (add 12 z))", "FB"),
        // a dead arm holding a βv redex: no step for it
        ("(lam (z) (if (lt 1 0) ((lam (x) (add x 1)) z) (sub z 1)))", "(lam (z) (sub z 1))", "FF"),
        // a fold inside a dead arm gets no step
        ("(lam (z) (if (lt 1 0) (add 2 3) (add z 1)))", "(lam (z) (add z 1))", "FF"),
        // operators outside their domain are left
        ("(lam (z) (add z (add (div 1 0) (mod 5 0))))", "(lam (z) (add z (add (div 1 0) (mod 5 0))))", ""),
        // inside a `Rec` body
        ("(rec f (n) (if (le n 0) (add 2 3) (f (sub n 1))))", "(rec f (n) (if (le n 0) 5 (f (sub n 1))))", "F"),
        // fold redexes that exist only after a distribute step and its βv steps
        ("(lam (z) ((if (lt z 0) (lam (y) (add y 1)) (lam (y) (sub y 1))) 7))", "(lam (z) (if (lt z 0) 8 6))", "DBFBF"),
        // one step rewrites both occurrences
        ("(lam (z) (add (mul (add 1 2) z) (add 1 2)))", "(lam (z) (add (mul 3 z) 3))", "F"),
        // a dead arm that is ill-typed, and one whose evaluation would fail
        ("(lam (z) (if (lt 1 0) (z 5) (add z 1)))", "(lam (z) (add z 1))", "FF"),
        ("(lam (z) (if (lt 1 0) (div z 0) (add z 1)))", "(lam (z) (add z 1))", "FF"),
    ]
}

#[test]
fn literal_folds_reach_their_hand_built_forms() {
    for (src, want, steps) in fold_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        assert_eq!(sp.term, parsed(want).1, "{src}");
        assert_eq!(kinds(&sp.trace), steps, "{src}");
    }
}

#[test]
fn a_folded_term_evaluates_as_its_source_does() {
    use crate::lang::eval::apply_term;
    for (src, _, _) in fold_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        for z in [3, -2] {
            assert_eq!(apply_term(&sp.store, sp.term, &[z]), apply_term(&s, h, &[z]), "{src} at {z}");
        }
    }
}

/// Typing one way (spec, "Why the step is sound"): the folded form of a typed source is typed.
#[test]
fn folded_forms_are_typed_whenever_their_sources_are() {
    for (src, _, _) in fold_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
        assert!(crate::verify::typing::well_typed(&s, h, 1).is_some(), "the source is typed: {src}");
        assert!(crate::verify::typing::well_typed(&sp.store, sp.term, 1).is_some(), "the folded form is typed: {src}");
    }
}

#[test]
fn a_wrapping_add_folds_to_the_rows_value() {
    // \z. z + (MAX + 1)  ->  \z. z + MIN
    let mut s = TermStore::new();
    let (z, max, one, min) = (s.var(0), s.lit(i64::MAX), s.lit(1), s.lit(i64::MIN));
    let sum = s.prim(op("add"), max, one);
    let (body, want) = (s.prim(op("add"), z, sum), s.prim(op("add"), z, min));
    let (h, want) = (s.abs(body), s.abs(want));
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!((sp.term, kinds(&sp.trace).as_str()), (want, "F"));
    assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, &[0]), Ok(i64::MIN));
}

/// A taken arm that is a lambda under the root's lambda: the entry's arity goes from 1 to 2, and the JIT's call with
/// two arguments agrees with `eval`.
#[test]
fn a_taken_lambda_arm_raises_the_entry_arity_and_the_jit_agrees() {
    let (s, h) = parsed("(lam (z) (if (lt 0 1) (lam (w) (add z w)) (lam (w) (sub z w))))");
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(sp.term, parsed("(lam (z w) (add z w))").1);
    assert_eq!(kinds(&sp.trace), "FF");
    let arity = |st: &TermStore, t| crate::jit::shape::peel(st, t).map(|p| p.0);
    assert_eq!((arity(&s, h), arity(&sp.store, sp.term)), (Some(1), Some(2)));
    let mut jit = crate::jit::JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[3, 4]), crate::lang::eval::apply_term(&s, h, &[3, 4]));
    assert_eq!(crate::lang::eval::apply_term(&s, h, &[3, 4]), Ok(7));
    // the folded term really installed (`jit.rs`: `stats.compiled` and `stats.interpreted` are `u64`s, `is_kernel_verified(h, n)` exists)
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0));
    assert!(jit.is_kernel_verified(h, 2));
}

#[test]
fn a_trace_cut_at_max_steps_among_folds_is_a_valid_prefix() {
    // MAX_STEPS + 1 products of two literals, summed: more fold redexes than the budget
    let sum = (0..=MAX_STEPS as i64).map(|i| format!("(mul {i} 2)")).reduce(|a, b| format!("(add {a} {b})")).unwrap();
    let (s, h) = parsed(&format!("(lam (z) (add z {sum}))"));
    let sp = specialise_checked(&s, h, &crate::verify::spec_check::Laws::default());
    assert_eq!(kinds(&sp.trace), "F".repeat(MAX_STEPS));
    assert!(find_fold(&sp.store, sp.term).is_some(), "a fold is left past the budget");
}

/// The engine asks `well_typed` of `h` at the call's count and compiles `applied(h, n)` (`spec_check.rs`) or a rewrite of
/// it: for an entry that answers a function, all three are typed at that count (`docs/proven.md`, "The applied term of a
/// typed entry is typed").
#[test]
fn the_applied_term_of_an_entry_is_typed_whenever_the_entry_is() {
    for src in ["(lam (x) ((lam (a b) (add a b)) x))", "(lam (x) (let (g (lam (y) (add x y))) g))"] {
        let (s, h) = parsed(src);
        let typed = |st: &TermStore, t| crate::verify::typing::well_typed(st, t, 2).is_some();
        assert!(typed(&s, h), "{src}: the entry is typed at 2");
        let (a_store, a) = crate::verify::spec_check::applied(&s, h, 2).expect("closed");
        assert!(typed(&a_store, a), "{src}: the applied term");
        let sp = specialise_checked(&a_store, a, &crate::verify::spec_check::Laws::default());
        assert!(typed(&sp.store, sp.term), "{src}: the specialised applied term");
    }
}

/// The walk on a call whose `if` has a constant condition, a shape `specialise` folds before any distribute step
/// (spec, Testing 6, rule (c)): the distributed form types where the source does, its dead arm ill-typed.
#[test]
fn a_distribute_step_under_a_constant_condition_keeps_the_term_typed() {
    let (s, h, out, trace) = walk_outer("(lam (z) ((if (lt 0 1) (lam (y) (add y z)) 5) 7))");
    assert_eq!(kinds(&trace), "D");
    assert_eq!(out, parsed("(lam (z) (if (lt 0 1) ((lam (y) (add y z)) 7) (5 7)))").1);
    assert_eq!(check(&s, h, &trace, out, &crate::verify::spec_check::Laws::default()), Ok(()));
    assert!(crate::verify::typing::well_typed(&s, h, 1).is_some() && crate::verify::typing::well_typed(&s, out, 1).is_some());
}

const XOR_LAW: (&str, &str) = ("(lam (x y) (xor (xor x y) y))", "(lam (x y) x)");

/// `(laws, source, its specialised form, the trace's kinds)`. The laws are written by hand (`laws_of`): each is true.
fn table_rows() -> Vec<(Laws, &'static str, &'static str, &'static str)> {
    use crate::testing::test_corpus::laws_of;
    let xor = || laws_of(&[XOR_LAW]);
    vec![
        (xor(), "(lam (z) (xor (xor z 7) 7))", "(lam (z) z)", "T"),
        // the fold comes first: the law's `(sub 0 -1)` is the literal 1 before the law is tried, and no longer matches
        (laws_of(&[("(lam (x) (add x (sub 0 -1)))", "(lam (x) (sub x -1))")]), "(lam (z) (add z (sub 0 -1)))", "(lam (z) (add z 1))", "F"),
        // a contraction makes the next instance
        (xor(), "(lam (a b) (xor (xor (xor (xor a b) b) b) b))", "(lam (a b) a)", "TT"),
        // innermost first: the outer node is an instance of the first law (it would leave `a`), the inner of the second
        (laws_of(&[("(lam (x y) (sub (add x y) y))", "(lam (x y) x)"), ("(lam (x) (add x 0))", "(lam (x) x)")]), "(lam (a) (sub (add a 0) 0))", "(lam (a) (sub a 0))", "T"),
        // a law whose rhs is not smaller (5 nodes to 5) is not taken
        (laws_of(&[("(lam (x y) (and x (xor y -1)))", "(lam (x y) (and x (xor x y)))")]), "(lam (a b) (and a (xor b -1)))", "(lam (a b) (and a (xor b -1)))", ""),
        // a compound argument is no instance
        (xor(), "(lam (a b) (xor (xor a (add b 1)) (add b 1)))", "(lam (a b) (xor (xor a (add b 1)) (add b 1)))", ""),
        // a binder used twice must meet the same leaf
        (xor(), "(lam (a b) (xor (xor a b) a))", "(lam (a b) (xor (xor a b) a))", ""),
        // under a lambda, before its βv
        (xor(), "(lam (a) ((lam (b) (xor (xor a b) b)) 5))", "(lam (a) a)", "TB"),
        // the arguments crossed against the binders
        (laws_of(&[("(lam (x y) (sub (add x y) y))", "(lam (x y) x)")]), "(lam (a b) (sub (add b a) a))", "(lam (a b) b)", "T"),
    ]
}

#[test]
fn table_steps_reach_their_hand_built_forms() {
    for (laws, src, want, steps) in table_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &laws);
        assert_eq!(sp.term, parsed(want).1, "{src}");
        assert_eq!(kinds(&sp.trace), steps, "{src}");
    }
}

#[test]
fn a_table_stepped_term_evaluates_as_its_source_does() {
    for (laws, src, ..) in table_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h, &laws);
        let args = &[3, -2, 7][..count_abs(&s, h)];
        assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, args), crate::lang::eval::apply_term(&s, h, args), "{src}");
    }
}
