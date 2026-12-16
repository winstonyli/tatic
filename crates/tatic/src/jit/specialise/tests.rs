use super::*;
use crate::verify::spec_check::check;
use crate::lang::term::PrimOp;

fn corpus(name: &str) -> (TermStore, Hash) {
    let (_, s, h) = crate::support::samples::corpus().into_iter().find(|(n, ..)| *n == name).unwrap();
    (s, h)
}

/// Specialises `h` and requires the checker to accept the result.
fn specialise_checked(s: &TermStore, h: Hash) -> Specialised {
    let sp = specialise(s, h);
    assert_eq!(check(s, h, &sp.trace, sp.term), Ok(()), "the checker rejected the specialiser's own trace");
    sp
}

#[test]
fn a_known_partial_application_becomes_plain_arithmetic() {
    // caller (add acc) n  ->  acc + n, in four steps: add acc, then
    // the two-argument caller spine, then (\y. acc + y) n.
    let (s, h) = corpus("partial_application_loop");
    let sp = specialise_checked(&s, h);
    assert_eq!(sp.trace.len(), 4, "{:?}", sp.trace);
    // rec f n acc = if n <= 0 then acc else f (n-1) (acc+n):
    // acc = Var(0), n = Var(1), f = Var(2).
    let mut w = TermStore::new();
    let (acc, n, f, zero, one) = (w.var(0), w.var(1), w.var(2), w.lit(0), w.lit(1));
    let cond = w.prim(PrimOp::Le, n, zero);
    let nm1 = w.prim(PrimOp::Sub, n, one);
    let sum = w.prim(PrimOp::Add, acc, n);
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
        t = s.prim(PrimOp::Add, t, t);
    }
    let lam = s.abs(t);
    let (y, x) = (s.var(0), s.var(1));
    let arg_body = s.prim(PrimOp::Add, y, x);
    let arg = s.abs(arg_body);
    let redex = s.app(lam, arg);
    let h = s.abs(redex);
    // A capturing closure used more than once is left alone.
    assert!(specialise_checked(&s, h).trace.is_empty());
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
    let sum = s.prim(PrimOp::Add, gx, gx);
    let inner = s.abs(sum);
    let head = s.abs(inner);
    let five = s.lit(5);
    let (y, z) = (s.var(0), s.var(1));
    let arg_body = s.prim(PrimOp::Add, y, z);
    let arg = s.abs(arg_body);
    let spine = s.app2(head, five, arg);
    let h = s.abs(spine);
    assert!(specialise_checked(&s, h).trace.is_empty());
}

#[test]
fn a_closure_created_and_called_at_once_is_reduced() {
    let (s, h) = corpus("capturing_closure_loop");
    let sp = specialise_checked(&s, h);
    assert_eq!(sp.trace.len(), 1, "{:?}", sp.trace);
    for args in [[0, 0], [1, 0], [5, 3], [100, -7]] {
        assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, &args), crate::lang::eval::apply_term(&s, h, &args), "args={args:?}");
    }
}

#[test]
fn a_rec_in_head_position_is_left_alone() {
    let (s, h) = corpus("closure_typed_loop_carried_parameter_loop");
    let sp = specialise_checked(&s, h);
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

/// `\x. (\g. rec f n. if n <= 0 then 0 else g n + f (n-1)) G`, where
/// `G` is `\y. y + x` (capturing) or `\y. y + 1` (closed). Under the
/// Rec's lambda: n = Var(0), f = Var(1), g = Var(2), x = Var(3).
fn loop_using(s: &mut TermStore, capturing: bool) -> Hash {
    let (v0, v1, v2, zero, one) = (s.var(0), s.var(1), s.var(2), s.lit(0), s.lit(1));
    let cond = s.prim(PrimOp::Le, v0, zero);
    let gn = s.app(v2, v0);
    let nm1 = s.prim(PrimOp::Sub, v0, one);
    let fn1 = s.app(v1, nm1);
    let sum = s.prim(PrimOp::Add, gn, fn1);
    let body = s.if_(cond, zero, sum);
    let abs = s.abs(body);
    let rec = s.rec(abs);
    let lam = s.abs(rec);
    let g_body = if capturing { s.prim(PrimOp::Add, v0, v1) } else { s.prim(PrimOp::Add, v0, one) };
    let g = s.abs(g_body);
    let redex = s.app(lam, g);
    s.abs(redex)
}

#[test]
fn a_capturing_closure_is_not_moved_into_a_loop_body() {
    let mut s = TermStore::new();
    let h = loop_using(&mut s, true);
    let sp = specialise_checked(&s, h);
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
    let sp = specialise_checked(&s, h);
    assert_eq!(sp.trace.len(), 2, "{:?}", sp.trace);
}

#[test]
fn a_non_value_argument_is_not_substituted() {
    // (\x. x + x) (1 / 0): substituting would evaluate the error twice
    // (harmless) but also, in general, change evaluation order. βv
    // never reduces it.
    let mut s = TermStore::new();
    let (v0, zero, one) = (s.var(0), s.lit(0), s.lit(1));
    let body = s.prim(PrimOp::Add, v0, v0);
    let lam = s.abs(body);
    let div = s.prim(PrimOp::Div, one, zero);
    let h = s.app(lam, div);
    let sp = specialise_checked(&s, h);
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
    let sp = specialise_checked(&s, omega);
    assert_eq!(sp.trace.len(), MAX_STEPS);
    assert_eq!(sp.term, omega);
}

#[test]
fn an_oversized_source_gets_the_empty_trace() {
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::oversized_source_with_a_shrinking_step(&mut s);
    assert_eq!(check(&s, h, &[], h).unwrap_err().reason, "source term larger than MAX_NODES");
    let sp = specialise(&s, h);
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

#[test]
fn an_open_source_gets_the_empty_trace() {
    // \n. if n == 777 then (\x. 0) v5 else 1: v5 is unbound, so the
    // redex is not βv and `eval` fails at n = 777.
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::open_redex_probe(&mut s);
    let sp = specialise(&s, h);
    assert!(sp.trace.is_empty(), "{:?}", sp.trace);
    assert_eq!(sp.term, h);
}

#[test]
fn every_corpus_term_specialises_to_something_the_checker_accepts_and_that_evaluates_the_same() {
    for (name, s, h) in crate::support::samples::corpus() {
        let sp = specialise_checked(&s, h);
        let arity = crate::jit::shape::peel(&s, h).map_or(0, |(k, ..)| k);
        for x in [0i64, 1, 2, 5, -3] {
            let args = vec![x; arity];
            assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, &args), crate::lang::eval::apply_term(&s, h, &args), "{name} args={args:?}");
        }
    }
}

/// Curries `base`, requires the reverse trace to check back to `base`, the entry's arity to be unchanged, and `well_typed`
/// to answer the same on the result as on `base`.
fn curried_checked(s: &TermStore, base: Hash) -> Specialised {
    let c = curry(s, base).expect("curry rewrites it");
    assert_eq!(check(&c.store, c.term, &c.trace, base), Ok(()), "the checker rejected the curry's own trace");
    // The full path: the bare `peel` here is this module's own.
    let arity = crate::jit::shape::peel(s, base).map(|p| p.0);
    assert_eq!(crate::jit::shape::peel(&c.store, c.term).map(|p| p.0), arity, "the entry's arity changed");
    assert_eq!(rec_arities(&c.store, c.term), rec_arities(s, base), "a `Rec`'s arity changed");
    let k = arity.unwrap_or(0);
    let typed = |st: &TermStore, h| crate::verify::typing::well_typed(st, h, k).is_some();
    assert_eq!(typed(&c.store, c.term), typed(s, base), "typing differs on the curried term");
    c
}

/// The binder count of every distinct `Rec` below `t`, sorted: the curry leaves each `Rec`'s chain flat.
fn rec_arities(s: &TermStore, t: Hash) -> Vec<usize> {
    let (mut seen, mut stack, mut out) = (HashSet::new(), vec![t], Vec::new());
    while let Some(u) = stack.pop() {
        if !seen.insert(u) {
            continue;
        }
        match *s.resolve(u) {
            Term::Var(_) | Term::Lit(_) => {}
            Term::Prim(_, a, b) | Term::App(a, b) => stack.extend([a, b]),
            Term::If(c, x, y) => stack.extend([c, x, y]),
            Term::Abs(b) => stack.push(b),
            Term::Rec(b) => {
                out.push(count_abs(s, b));
                stack.push(b);
            }
        }
    }
    out.sort();
    out
}

fn parsed(src: &str) -> (TermStore, Hash) {
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, src).expect("parses");
    (s, h)
}

#[test]
fn curry_rewrites_check_and_are_unary() {
    let built: Vec<(TermStore, Hash)> = [
        crate::testing::test_corpus::inconsistent_arity_runtime_chosen_instance as fn(&mut TermStore) -> Hash,
        crate::testing::test_corpus::inconsistent_arity_capturing_instance,
        |s| crate::support::samples::mixed_arity_closure_loop(s, 150),
    ]
    .into_iter()
    .map(|f| {
        let mut s = TermStore::new();
        let h = f(&mut s);
        (s, h)
    })
    .collect();
    let sources = [
        // a shared lambda: the App-headed root's `\f g` is not the entry, so it gets its own redex; the two `\a b`
        // copies share one
        ("((let (f (lam (a b) (add a b))) (lam (g) (add (f 1 2) (g 3 4)))) (lam (a b) (add a b)))", Some(2)),
        // a plain lambda equal to a link of another chain
        ("((let (f (lam (p a b) (add a b))) (lam (g) (add (f 1 2 3) (g 4 5)))) (lam (a b) (add a b)))", None),
        // a `Rec` body equal to a plain lambda; the rec is called directly, so no closure value takes two arguments
        ("(let (h (lam (a b) (add a b))) (add (h 3 4) ((rec f (a b) (add a b)) 1 2)))", None),
        // the one shared `I` wraps `\b. a + b : Int -> Int` and `\h. h a : (Int -> Int) -> Int`
        ("((let (f (lam (a b) (add a b))) (lam (g) (add (f 1 2) (g 3 (lam (x) (add x 1)))))) (lam (a h) (h a)))", Some(3)),
    ];
    let typed_twice = sources[3].0;
    for (s, h, steps) in built.into_iter().map(|(s, h)| (s, h, None)).chain(sources.into_iter().map(|(src, n)| {
        let (s, h) = parsed(src);
        (s, h, n)
    })) {
        let c = curried_checked(&s, h);
        if let Some(n) = steps {
            assert_eq!(c.trace.len(), n, "{:?}", c.trace);
        }
        assert!(crate::jit::compile::build(&c.store, c.term).expect("builds").2.nested.iter().flatten().all(|&n| n));
    }
    let (s, h) = parsed(typed_twice);
    assert!(crate::verify::typing::well_typed(&s, h, 0).is_some(), "the base is typable");
}

#[test]
fn curry_declines_what_it_cannot_certify() {
    // nothing to insert: the entry's own chain stays flat
    let (s, h) = parsed("(lam (a b) (add a b))");
    assert!(curry(&s, h).is_none());
    // the base holds `I (\..)`, which the replay contracts with the inserted ones, so it misses the base
    let (s, h) = parsed("((let (f (lam (p a b) (add a b))) (lam (g) (add (f 1 2 3) (g 4 5)))) (let (z (lam (a b) (add a b))) z))");
    assert!(curry(&s, h).is_none());
}

#[test]
fn curry_keeps_a_base_identity_redex_whose_argument_is_not_a_lambda() {
    // `(\k. k) (x + 1)` is the base's own `I e` with `e` not a lambda: kept, and only `\a b` is curried
    let (s, h) = parsed("(lam (x) (add (let (k (add x 1)) k) (let (f (lam (a b) (add a b))) (f 1 2))))");
    let c = curried_checked(&s, h);
    assert_eq!(c.trace.len(), 1);
}

#[test]
fn curry_declines_an_open_or_oversized_base() {
    // \x. (\f. f 1 2) (\a b. a + b + v9), with v9 free
    let mut s = TermStore::new();
    let (a, b, v, one, two, f) = (s.var(1), s.var(0), s.var(9), s.lit(1), s.lit(2), s.var(0));
    let ab = s.prim(PrimOp::Add, a, b);
    let body = s.prim(PrimOp::Add, ab, v);
    let inner = s.abs(body);
    let lam = s.abs(inner);
    let call = s.app2(f, one, two);
    let fun = s.abs(call);
    let app = s.app(fun, lam);
    let h = s.abs(app);
    assert!(curry(&s, h).is_none(), "an open base");
    // \x. P0 + .. + P256 with Pi = (\a b. a + b + i) x x: one more distinct redex than the step cap
    let mut s = TermStore::new();
    let (a, b, x) = (s.var(1), s.var(0), s.var(0));
    let ab = s.prim(PrimOp::Add, a, b);
    let mut sum = None;
    for i in 0..=MAX_STEPS as i64 {
        let n = s.lit(i);
        let body = s.prim(PrimOp::Add, ab, n);
        let inner = s.abs(body);
        let lam = s.abs(inner);
        let p = s.app2(lam, x, x);
        sum = Some(match sum {
            None => p,
            Some(t) => s.prim(PrimOp::Add, t, p),
        });
    }
    let h = s.abs(sum.unwrap());
    assert!(size(&s, h) <= MAX_NODES, "the base is under the node cap, so the decline is the step cap's");
    assert!(curry(&s, h).is_none(), "more redexes than MAX_STEPS");
}

fn eta_count(c: &Specialised) -> usize {
    c.trace.iter().filter(|t| t.kind == Kind::Eta).count()
}

#[test]
fn curry_expands_every_rec_under_application() {
    for (name, src, etas) in crate::testing::test_corpus::rec_expansions() {
        let (s, h) = parsed(&src);
        let c = curried_checked(&s, h);
        assert_eq!(eta_count(&c), etas, "{name}: {:?}", c.trace);
        let args: &[i64] = if crate::jit::shape::peel(&s, h).is_some() { &[3] } else { &[] };
        assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, args), crate::lang::eval::apply_term(&s, h, args), "{name}");
    }
}

#[test]
fn curry_expands_one_rec_under_two_lambda_depths() {
    let src = crate::testing::test_corpus::expand_shorthand;
    // R2 is closed: the expansions at depth 0 and under `\u` are one eta redex, one `Eta` step
    let (s, h) = parsed(&src("(lam (p) (add (let (h (R2 3)) (h 1)) (let (g (lam (u) (let (k (R2 4)) (k u)))) (g 5))))"));
    let c = curried_checked(&s, h);
    assert_eq!(eta_count(&c), 1, "{:?}", c.trace);
    // a `Rec` that mentions the outer `z` is a different term at each depth (its `Var` indices differ): two steps
    let rz = "(rec f (n acc) (if (le n 0) (add acc z) (f (sub n 1) (mul n acc))))";
    let (s, h) = parsed(&format!("(lam (z) (add (let (h ({rz} 3)) (h 1)) (let (g (lam (u) (let (k ({rz} 4)) (k u)))) (g 5))))"));
    let c = curried_checked(&s, h);
    assert_eq!(eta_count(&c), 2, "{:?}", c.trace);
    for args in [[2], [7]] {
        assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, &args), crate::lang::eval::apply_term(&s, h, &args));
    }
}

#[test]
fn curry_orders_nested_eta_steps_outermost_first() {
    // an expansion inside another's `R`: the outer redex still holds the inner wrapper, so the inner step must follow it
    for (name, src, etas) in crate::testing::test_corpus::rec_expansions() {
        if etas < 2 {
            continue;
        }
        let (s, h) = parsed(&src);
        let c = curried_checked(&s, h);
        let first = c.trace.iter().position(|t| t.kind == Kind::Eta).unwrap();
        let mut trace = c.trace.clone();
        trace[first..].reverse();
        assert!(check(&c.store, c.term, &trace, h).is_err(), "{name}: the checker accepted the `Eta` steps innermost first");
    }
}

#[test]
fn curry_orders_eta_steps_by_containment_not_by_build_order() {
    // `q` mentions `z`, so its expansion inside `f`'s is lifted in `f`'s redex; five binders deeper the same expansion
    // is that lifted term. Whichever is built last, the step for `f`'s redex must come before it.
    let q = "(rec q (a b) (if (le a 0) (add b z) (q (sub a 1) b)))";
    let a = format!("(let (h ((rec f (n acc) (if (le n 0) (let (k ({q} n)) (k acc)) (f (sub n 1) acc))) 3)) (h 1))");
    let b = format!("((lam (p1 p2 p3 p4 p5) (let (k ({q} p1)) (k p2))) 1 2 3 4 5)");
    for src in [format!("(lam (z) (add {a} {b}))"), format!("(lam (z) (add {b} {a}))")] {
        let (s, h) = parsed(&src);
        // not `curried_checked`: it counts distinct `Rec`s, and the lift makes two of the base's `q`s one term
        let c = curry(&s, h).expect("curry rewrites it");
        assert_eq!(check(&c.store, c.term, &c.trace, h), Ok(()), "{src}");
        assert_eq!(eta_count(&c), 3, "{src}");
        for args in [[2], [7]] {
            assert_eq!(crate::lang::eval::apply_term(&c.store, c.term, &args), crate::lang::eval::apply_term(&s, h, &args));
        }
    }
}

#[test]
fn curry_leaves_what_is_not_an_under_application() {
    for src in [
        // the entry rec itself
        "R2",
        // saturated
        "(lam (z) (R2 z 4))",
        // one binder: never expanded
        "(let (h (rec f (n) (if (le n 0) 0 (f (sub n 1))))) (h 3))",
    ] {
        let (s, h) = parsed(&crate::testing::test_corpus::expand_shorthand(src));
        assert!(curry(&s, h).is_none(), "{src}");
    }
}

#[test]
fn curry_keeps_a_base_identity_redex_over_a_rec_partial_application() {
    let src = crate::testing::test_corpus::expand_shorthand;
    let (s, h) = parsed(&src("(lam (n) (let (g (let (k (R2 (add n 1))) k)) (g 9)))"));
    assert_eq!(eta_count(&curried_checked(&s, h)), 1);
    let (s, h) = parsed(&src("(let (k R2) k)"));
    assert_eq!(eta_count(&curried_checked(&s, h)), 1);
}

#[test]
fn curry_declines_a_base_that_holds_an_expansions_eta_redex() {
    let src = crate::testing::test_corpus::expand_shorthand;
    // `\a b. R2 a b` is the redex the expansion of the bare `R2` makes: contracting it too misses the base
    let (s, h) = parsed(&src("(lam (p) (add (let (h (lam (a b) (R2 a b))) (h 1 2)) (let (h R2) (h 3 4))))"));
    assert!(curry(&s, h).is_none());
    let (s, h) = parsed(&src("(lam (p) (add (let (h (lam (a b) (R2 b a))) (h 1 2)) (let (h R2) (h 3 4))))"));
    assert_eq!(eta_count(&curried_checked(&s, h)), 1);
    // an eta shape and no expansion: curried with `BetaV` steps only
    let (s, h) = parsed(&src("(lam (p) (let (h (lam (a b) (R2 a b))) (h 1 2)))"));
    let c = curried_checked(&s, h);
    assert!(!c.trace.is_empty() && eta_count(&c) == 0, "{:?}", c.trace);
    // the held redex's `Rec` has an under-application inside it: the base holds the redex with that one unexpanded, a
    // different term from the recorded redex, and the checker would still contract its rewritten form
    let f = src("(rec f (n acc) (if (le n 0) (let (k (R2 acc)) (k 2)) (f (sub n 1) (mul n acc))))");
    let (s, h) = parsed(&format!("(lam (p) (add (let (h (lam (a b) ({f} a b))) (h 1 2)) (let (h ({f} 3)) (h 1))))"));
    assert!(curry(&s, h).is_none());
}

#[test]
fn curry_output_is_typed_whenever_its_base_is() {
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
        let c = curry(&s, h).expect("curries");
        let typed = |st: &TermStore, t| crate::verify::typing::well_typed(st, t, arity).is_some();
        assert!(typed(&s, h), "the base is typable");
        assert!(typed(&c.store, c.term), "the curried term is typable");
    }
}

#[test]
fn curry_declines_expansions_past_the_step_cap() {
    // \x. P0 + .. + P128, Pi = (\h. h 1) (Ri x) with Ri a rec of two binders whose base case is `acc + i`: each
    // expansion is one `BetaV` and one `Eta`, so 129 of them need more than MAX_STEPS
    let sum = (0..=128)
        .map(|i| format!("(let (h ((rec f (n acc) (if (le n 0) (add acc {i}) (f (sub n 1) (mul n acc)))) x)) (h 1))"))
        .reduce(|sum, p| format!("(add {sum} {p})"))
        .unwrap();
    let (s, h) = parsed(&format!("(lam (x) {sum})"));
    assert!(size(&s, h) <= MAX_NODES, "the base is under the node cap, so the decline is the step cap's");
    assert!(curry(&s, h).is_none());
    let _ = crate::jit::compile::compile_specialised(&s, h);
}

/// The trace as one letter per step: B (βv), E (η), D (distribute), F (fold).
fn kinds(trace: &[Step]) -> String {
    trace.iter().map(|t| match t.kind { Kind::BetaV => 'B', Kind::Eta => 'E', Kind::Dist => 'D', Kind::Fold => 'F' }).collect()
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
        let sp = specialise_checked(&s, h);
        assert_eq!(sp.term, parsed(want).1, "{src}");
        assert_eq!(kinds(&sp.trace), steps, "{src}");
    }
}

#[test]
fn distributed_forms_are_typed_whenever_their_sources_are() {
    for (src, _, _, arity) in dist_rows() {
        let Some(arity) = arity else { continue };
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h);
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
        assert_eq!(check(&s, h, &trace, out), Ok(()), "{src}");
    }
}

#[test]
fn a_trace_cut_at_max_steps_mid_spine_is_a_valid_prefix() {
    // MAX_STEPS - 1 βv redexes ahead of a two-argument if-headed call: the first argument's step is the last one the
    // budget allows, and the second argument stays on the new head
    let ahead = (0..MAX_STEPS - 1).map(|i| format!("((lam (x) (add x {i})) z)")).reduce(|a, b| format!("(add {a} {b})")).unwrap();
    let (f, g) = ("(lam (p q) (add p q))", "(lam (p q) (sub p q))");
    let (s, h) = parsed(&format!("(lam (z) (add {ahead} ((if (lt z 0) {f} {g}) 1 2)))"));
    let sp = specialise_checked(&s, h);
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
        let sp = specialise_checked(&s, h);
        assert!(kinds(&sp.trace).contains('D'), "{src}");
        let (want, got) = (apply_term(&s, h, &[1]), apply_term(&sp.store, sp.term, &[1]));
        assert_eq!(want.is_err(), fails, "{src}: {want:?}");
        assert_eq!(got, want, "{src}");
    }
    // the first row's error is the condition's, the third's the argument's: both `DivisionError`, so tell the first
    // apart by a condition that fails another way
    let (s, h) = parsed("((if (lam (x) x) 5 6) (div 2 0))");
    let sp = specialise_checked(&s, h);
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
        let sp = specialise_checked(&s, h);
        assert_eq!(sp.term, parsed(want).1, "{src}");
        assert_eq!(kinds(&sp.trace), steps, "{src}");
    }
}

#[test]
fn a_folded_term_evaluates_as_its_source_does() {
    use crate::lang::eval::apply_term;
    for (src, _, _) in fold_rows() {
        let (s, h) = parsed(src);
        let sp = specialise_checked(&s, h);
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
        let sp = specialise_checked(&s, h);
        assert!(crate::verify::typing::well_typed(&s, h, 1).is_some(), "the source is typed: {src}");
        assert!(crate::verify::typing::well_typed(&sp.store, sp.term, 1).is_some(), "the folded form is typed: {src}");
    }
}

#[test]
fn a_wrapping_add_folds_to_the_rows_value() {
    // \z. z + (MAX + 1)  ->  \z. z + MIN
    let mut s = TermStore::new();
    let (z, max, one, min) = (s.var(0), s.lit(i64::MAX), s.lit(1), s.lit(i64::MIN));
    let sum = s.prim(PrimOp::Add, max, one);
    let (body, want) = (s.prim(PrimOp::Add, z, sum), s.prim(PrimOp::Add, z, min));
    let (h, want) = (s.abs(body), s.abs(want));
    let sp = specialise_checked(&s, h);
    assert_eq!((sp.term, kinds(&sp.trace).as_str()), (want, "F"));
    assert_eq!(crate::lang::eval::apply_term(&sp.store, sp.term, &[0]), Ok(i64::MIN));
}

/// A taken arm that is a lambda under the root's lambda: the entry's arity goes from 1 to 2, and the JIT's call with
/// two arguments agrees with `eval`.
#[test]
fn a_taken_lambda_arm_raises_the_entry_arity_and_the_jit_agrees() {
    let (s, h) = parsed("(lam (z) (if (lt 0 1) (lam (w) (add z w)) (lam (w) (sub z w))))");
    let sp = specialise_checked(&s, h);
    assert_eq!(sp.term, parsed("(lam (z w) (add z w))").1);
    assert_eq!(kinds(&sp.trace), "FF");
    let arity = |st: &TermStore, t| crate::jit::shape::peel(st, t).map(|p| p.0);
    assert_eq!((arity(&s, h), arity(&sp.store, sp.term)), (Some(1), Some(2)));
    let mut jit = crate::jit::JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[3, 4]), crate::lang::eval::apply_term(&s, h, &[3, 4]));
    assert_eq!(crate::lang::eval::apply_term(&s, h, &[3, 4]), Ok(7));
    // the folded term really installed (`jit.rs`: `stats.compiled` and `stats.interpreted` are `u64`s, `is_kernel_verified(h)` exists)
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0));
    assert!(jit.is_kernel_verified(h));
}

#[test]
fn a_trace_cut_at_max_steps_among_folds_is_a_valid_prefix() {
    // MAX_STEPS + 1 products of two literals, summed: more fold redexes than the budget
    let sum = (0..=MAX_STEPS as i64).map(|i| format!("(mul {i} 2)")).reduce(|a, b| format!("(add {a} {b})")).unwrap();
    let (s, h) = parsed(&format!("(lam (z) (add z {sum}))"));
    let sp = specialise_checked(&s, h);
    assert_eq!(kinds(&sp.trace), "F".repeat(MAX_STEPS));
    assert!(find_fold(&sp.store, sp.term).is_some(), "a fold is left past the budget");
}

/// The walk on a call whose `if` has a constant condition, a shape `specialise` folds before any distribute step
/// (spec, Testing 6, rule (c)): the distributed form types where the source does, its dead arm ill-typed.
#[test]
fn a_distribute_step_under_a_constant_condition_keeps_the_term_typed() {
    let (s, h, out, trace) = walk_outer("(lam (z) ((if (lt 0 1) (lam (y) (add y z)) 5) 7))");
    assert_eq!(kinds(&trace), "D");
    assert_eq!(out, parsed("(lam (z) (if (lt 0 1) ((lam (y) (add y z)) 7) (5 7)))").1);
    assert_eq!(check(&s, h, &trace, out), Ok(()));
    assert!(crate::verify::typing::well_typed(&s, h, 1).is_some() && crate::verify::typing::well_typed(&s, out, 1).is_some());
}
