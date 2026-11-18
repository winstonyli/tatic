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
