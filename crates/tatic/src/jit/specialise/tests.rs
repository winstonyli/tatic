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
        // a `Rec` body equal to a plain lambda; the rec is called directly, so the module stays unary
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
        assert!(crate::jit::compile::build(&c.store, c.term).expect("builds").0.unary());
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
    c.trace.iter().filter(|t| matches!(t, Step::Eta { .. })).count()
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
