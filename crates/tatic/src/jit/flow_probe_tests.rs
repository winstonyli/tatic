//! An off-sample probe of the closure width rule (`ir::Module::flow_widths_agree`): 38 shapes where a closure of one
//! width may reach a call of another through a parameter, a capture, an `If` result, a loop-carried parameter or an
//! over-application. Each runs on 18 inputs (1000 is where the planted call is made) and must agree with `eval`. Run it by
//! name with `--ignored --nocapture`: one line per shape says whether it installed, and curried or flat.
use crate::jit::JitEngine;
use crate::lang::eval;
use crate::lang::term::TermStore;
use std::panic::{catch_unwind, AssertUnwindSafe};

pub(crate) const SHAPES: &[(&str, &str)] = &[
    ("c0-control-same-width", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (g 1 2) n)))"),
    ("a1-param-rec2-value", "(lam (n) (let (g (rec f (a b) (add (add a b) n))) (if (eq n 1000) (g 1) n)))"),
    ("a2-param-abs2-value", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (g 1) n)))"),
    ("a3-param-pap-of-3-to-2", "(lam (n) (let (g (let (a n) (lam (b c) (add (add (add a b) c) n)))) (if (eq n 1000) (g 1) n)))"),
    ("a4-param-abs3-called-2", "(lam (n) (let (g (lam (x y z) (add (add (add x y) z) n))) (if (eq n 1000) (g 1 2) n)))"),
    ("b1-capture-abs2", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (let (k 1) (if (eq n 1000) (g k) n))))"),
    ("b2-capture-pap", "(lam (n) (let (g (let (a n) (lam (b c) (add (add (add a b) c) n)))) (let (k 1) (if (eq n 1000) (g k) n))))"),
    ("c1-if-result", "(lam (n) (let (h (if (eq n 1000) (lam (x y) (add x y)) (lam (x) (add x n)))) (if (eq n 1000) (h 1) n)))"),
    ("c2-if-result-pap", "(lam (n) (let (h (if (eq n 1000) (let (a n) (lam (b c) (add (add (add a b) c) n))) (lam (x) (add x n)))) (if (eq n 1000) (h 1) n)))"),
    ("d1-letbound-value-called-both", "(lam (n) (let (v (lam (x y) (add (add x y) n))) (if (eq n 1000) (v 1) (v 5 6))))"),
    ("d2-letbound-recursive2", "(lam (n) (let (v (rec f (a b) (if (le a 0) b (f (sub a 1) (add b n))))) (if (eq n 1000) (v 1) n)))"),
    ("e1-overapp-result-pap", "(lam (n) (let (f ((let (a (add n 3)) (lam (b) (let (k (lam (c d e) (add (add (sub (add (mul a b) c) d) e) n))) k))) 1 2)) (if (eq n 1000) (f 5) n)))"),
    ("e2-overapp-result-abs2", "(lam (n) (let (f ((let (a (add n 3)) (lam (b) (let (k (lam (c d) (add (sub (add (mul a b) c) d) n))) k))) 1)) (if (eq n 1000) (f 5) n)))"),
    ("f1-swapped-two-vars", "(lam (n) ((let (g (lam (x y) (add x y))) (lam (h) (if (eq n 1000) (g 1) (h 1 2)))) (lam (x) (add x n))))"),
    ("f2-swapped-two-vars-unary-ok", "(lam (n) ((let (g (lam (x) (add x n))) (lam (h) (if (eq n 1000) (g 1) (h 1 2)))) (lam (x y) (add x y))))"),
    ("g1-loop-carried", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (g 1) n) (f (sub k 1) g))) 3 (lam (x y) (add (add x y) n))))"),
    ("g2-loop-carried-curried-mix", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (g 1) n) (f (sub k 1) g))) 3 (if (eq n 1000) (lam (x y) (add (add x y) n)) (lam (x) (add x n)))))"),
    ("p1-partial-call-then-call-result", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))"),
    ("p2-curried-called-with-2", "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 1000) (g 1 2) n)))"),
    ("p5-flow-through-param", "(lam (n) (let (g (lam (x y) (add x y))) (let (h g) (if (eq n 1000) (h 1) n))))"),
    ("p6-poly-id-result-called", "(lam (n) (let (id (lam (k) k)) (if (eq n 1000) (id (lam (x y) (add x y)) 1) n)))"),
    ("p7-control-overapp-flat", "(lam (n) (let (g (lam (x y) (add x y))) (if (eq n 1000) (g 1 2) n)))"),
    ("p9-if-callee-mixed", "(lam (n) ((if (eq n 1000) (lam (x y) (add x y)) (lam (x y) (mul x y))) 3 4))"),
    ("p11-pap-of-rec3", "(lam (n) (let (g ((rec f (a b c) (add (add (add a b) c) n)) n)) (if (eq n 1000) (g 1) n)))"),
    ("p12-loop-carried-partial", "(lam (n) ((rec f (k g) (if (le k 0) (g 5 6) (f (sub k 1) (g n)))) (if (eq n 1000) 1 0) (lam (x y) (add (add x y) n))))"),
    ("p13-loop-carried-partial-rare", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (g 5 6) n) (f (sub k 1) (g n)))) 1 (lam (x y) (add (add x y) n))))"),
    ("q1-param-wellTyped-nonconstant", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))"),
    ("q2-capture-wellTyped-nonconstant", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))) (let (k 1) (if (eq n 1000) (let (r (g k)) (r 2)) n))))"),
    ("q3-overapp-result", "(lam (n) (let (f ((let (a n) (lam (k) k)) (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n))))) (if (eq n 1000) (let (r (f 5)) (r 2)) n)))"),
    ("q4-if-result", "(lam (n) (let (h (if (eq n 7) (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n))) (lam (x y) (sub x y)))) (if (eq n 1000) (let (r (h 1)) (r 2)) n)))"),
    ("q5-rec-value", "(lam (n) (let (v (rec f (a b) (if (le a 0) b (f (sub a 1) (add b n))))) (if (eq n 1000) (let (r (v 1)) (r 2)) n)))"),
    ("q6-pap-3-to-2", "(lam (n) (let (g (let (a (mul n n)) (lam (b c) (add (add (mul a b) c) n)))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))"),
    ("q7-swapped-vars-wellTyped", "(lam (n) ((let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))) (lam (h) (if (eq n 1000) (let (r (g 1)) (r 2)) (h 1 2)))) (lam (x y) (add x y))))"),
    ("q8-captured-in-rec-loop", "(lam (n) ((rec f (k g) (if (le k 0) (if (eq n 1000) (let (r (g 1)) (r 2)) n) (f (sub k 1) g))) 3 (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (add (mul x y) n)))))"),
    ("r1-nocapture-if-value", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (if (eq n 1000) (let (r (g 1)) (r 2)) n)))"),
    ("r2-nocapture-capture-call", "(lam (n) (let (g (if (eq n 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (let (k 1) (if (eq n 1000) (let (r (g k)) (r 2)) n))))"),
    ("r3-nocapture-rec-values", "(lam (n) (let (v (if (eq n 5) (rec f (a b) (add a b)) (rec f (a b) (sub a b)))) (if (eq n 1000) (let (r (v 1)) (r 2)) n)))"),
    ("r4-rec-loop-with-hole", "(lam (n) ((rec f (k m) (if (le k 0) 0 (add (if (eq m 1000) (let (g (if (eq m 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (let (r (g 1)) (r 2))) m) (f (sub k 1) m)))) 3 n))"),
];

#[test]
#[ignore = "prints one line per shape; run by name"]
fn closure_widths_agree_along_every_flow_probe() {
    std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(|| {
        for &(name, src) in SHAPES {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, src).unwrap_or_else(|e| panic!("S2 {name}: {src}: {e}"));
            println!("S2 {name} :: {src}");
            let tc = catch_unwind(AssertUnwindSafe(|| {
                let typed = crate::verify::typing::well_typed(&s, h, crate::jit::shape::peel(&s, h).map_or(1, |p| p.0)).is_some();
                let comp = crate::jit::compile::compile_specialised(&s, h);
                match comp {
                    None => format!("well_typed={typed} compile_specialised=None(declined/interpreted)"),
                    Some(c) => {
                        let (ps, pt) = c.specialised.as_ref().map_or((&s, h), |(st, t)| (st, *t));
                        let unary = crate::jit::compile::build(ps, pt).map(|(m, _)| m.unary());
                        let v = crate::proof::gate::gate(tatic_wasm::wasm::table(), ps, pt, &c.frag);
                        format!("well_typed={typed} compiled specialised={} module_unary_after_nest={unary:?} gate={v:?}", c.specialised.is_some())
                    }
                }
            }));
            println!("S2 {name} STATIC {}", tc.unwrap_or_else(|_| "PANIC".into()));
            let r = catch_unwind(AssertUnwindSafe(|| {
            {
                let r = catch_unwind(AssertUnwindSafe(|| {
                    let c = crate::jit::compile::compile_specialised(&s, h);
                    let (ps, pt) = match &c { Some(c) => c.specialised.as_ref().map_or((&s, h), |(st, t)| (st, *t)), None => (&s, h) };
                    format!("closure_expr={} tail_rec_universal={} calls_a_parameter(proof_term)={}", crate::proof::prove_closure_expr(ps, pt).is_some(), crate::proof::prove_tail_recursive_universal(ps, pt).is_some(), super::calls_a_parameter(ps, pt))
                }));
                println!("S2 {name} PROVERS {}", r.unwrap_or_else(|_| "PANIC".into()));
            }
                let mut jit = JitEngine::new();
                let mut bad = vec![];
                let mut errs = 0;
                let ins = [-1000i64, -50, -7, -3, -1, 0, 1, 2, 3, 5, 9, 17, 64, 999, 1000, 1001, 123456, 1 << 33];
                for n in ins {
                    let (got, want) = (jit.apply(&s, h, &[n]), eval::apply_term(&s, h, &[n]));
                    if want.is_err() { errs += 1; }
                    if got != want { bad.push((n, got, want)); }
                }
                (bad, errs, ins.len(), jit.stats, jit.is_kernel_verified(h))
            }));
            match r {
                Ok((bad, errs, n, st, inst)) => {
                    println!("S2 {name} JIT inputs={n} eval_errs={errs} MISMATCHES={bad:?} installed={inst} compiled={} specialised={} interpreted={} ill_typed={} no_universal={} verify_fail={}", st.compiled, st.specialised, st.interpreted, st.declined_ill_typed, st.declined_no_universal_proof, st.verification_failures);
                    assert!(bad.is_empty(), "{name} disagrees with eval");
                }
                Err(_) => panic!("S2 {name} JIT PANIC"),
            }
        }
    }).unwrap().join().unwrap();
}
