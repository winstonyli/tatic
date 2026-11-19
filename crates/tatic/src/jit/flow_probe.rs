//! An off-sample probe of the closure width rule (`ir::Module::flow_widths_agree`): 43 shapes where a closure of one
//! width may reach a call of another through a parameter, a capture, an `If` result, a loop-carried parameter or an
//! over-application. Each runs on 18 inputs (1000 is where the planted call is made) and must agree with `eval`. Run it by
//! name with `--ignored --nocapture`: one line per shape says whether it installed, and curried or flat.
use crate::jit::JitEngine;
use crate::lang::eval;
use crate::lang::term::TermStore;
use std::panic::{catch_unwind, AssertUnwindSafe};

const SHAPES: &[(&str, &str)] = &[
    ("c0-control-same-width", r"\n. (\g. if n == 1000 then g 1 2 else n) (\x y. x + y + n)"),
    ("a1-param-rec2-value", r"\n. (\g. if n == 1000 then g 1 else n) (rec f a b = a + b + n)"),
    ("a2-param-abs2-value", r"\n. (\g. if n == 1000 then g 1 else n) (\x y. x + y + n)"),
    ("a3-param-pap-of-3-to-2", r"\n. (\g. if n == 1000 then g 1 else n) ((\a b c. a + b + c + n) n)"),
    ("a4-param-abs3-called-2", r"\n. (\g. if n == 1000 then g 1 2 else n) (\x y z. x + y + z + n)"),
    ("b1-capture-abs2", r"\n. (\g. (\k. if n == 1000 then g k else n) 1) (\x y. x + y + n)"),
    ("b2-capture-pap", r"\n. (\g. (\k. if n == 1000 then g k else n) 1) ((\a b c. a + b + c + n) n)"),
    ("c1-if-result", r"\n. (\h. if n == 1000 then h 1 else n) (if n == 1000 then (\x y. x + y) else (\x. x + n))"),
    ("c2-if-result-pap", r"\n. (\h. if n == 1000 then h 1 else n) (if n == 1000 then (\a b c. a + b + c + n) n else (\x. x + n))"),
    ("d1-letbound-value-called-both", r"\n. (\v. if n == 1000 then v 1 else v 5 6) (\x y. x + y + n)"),
    ("d2-letbound-recursive2", r"\n. (\v. if n == 1000 then v 1 else n) (rec f a b = if a <= 0 then b else f (a - 1) (b + n))"),
    ("e1-overapp-result-pap", r"\n. (\f. if n == 1000 then f 5 else n) ((\a b. (\k. k) (\c d e. a * b + c - d + e + n)) (n + 3) 1 2)"),
    ("e2-overapp-result-abs2", r"\n. (\f. if n == 1000 then f 5 else n) ((\a b. (\k. k) (\c d. a * b + c - d + n)) (n + 3) 1)"),
    ("f1-swapped-two-vars", r"\n. (\g h. if n == 1000 then g 1 else h 1 2) (\x y. x + y) (\x. x + n)"),
    ("f2-swapped-two-vars-unary-ok", r"\n. (\g h. if n == 1000 then g 1 else h 1 2) (\x. x + n) (\x y. x + y)"),
    ("g1-loop-carried", r"\n. (rec f k g = if k <= 0 then (if n == 1000 then g 1 else n) else f (k - 1) g) 3 (\x y. x + y + n)"),
    ("g2-loop-carried-curried-mix", r"\n. (rec f k g = if k <= 0 then (if n == 1000 then g 1 else n) else f (k - 1) g) 3 (if n == 1000 then (\x y. x + y + n) else (\x. x + n))"),
    ("p1-partial-call-then-call-result", r"\n. (\g. if n == 1000 then (\r. r 2) (g 1) else n) (\x y. x + y + n)"),
    ("p2-curried-called-with-2", r"\n. (\g. if n == 1000 then g 1 2 else n) (\x. \y. x + y + n)"),
    ("p5-flow-through-param", r"\n. (\g. (\h. if n == 1000 then h 1 else n) g) (\x y. x + y)"),
    ("p6-poly-id-result-called", r"\n. (\id. if n == 1000 then (id (\x y. x + y)) 1 else n) (\k. k)"),
    ("p7-control-overapp-flat", r"\n. (\g. if n == 1000 then (g 1) 2 else n) (\x y. x + y)"),
    ("p9-if-callee-mixed", r"\n. (if n == 1000 then (\x y. x + y) else (\x. \y. x * y)) 3 4"),
    ("p11-pap-of-rec3", r"\n. (\g. if n == 1000 then g 1 else n) ((rec f a b c = a + b + c + n) n)"),
    ("p12-loop-carried-partial", r"\n. (rec f k g = if k <= 0 then g 5 6 else f (k - 1) (g n)) (if n == 1000 then 1 else 0) (\x y. x + y + n)"),
    ("p13-loop-carried-partial-rare", r"\n. (rec f k g = if k <= 0 then (if n == 1000 then g 5 6 else n) else f (k - 1) (g n)) 1 (\x y. x + y + n)"),
    ("q1-param-wellTyped-nonconstant", r"\n. (\g. if n == 1000 then (\r. r 2) (g 1) else n) (if n == 5 then (\x y. x + y) else (\x y. x * y + n))"),
    ("q2-capture-wellTyped-nonconstant", r"\n. (\g. (\k. if n == 1000 then (\r. r 2) (g k) else n) 1) (if n == 5 then (\x y. x + y) else (\x y. x * y + n))"),
    ("q3-overapp-result", r"\n. (\f. if n == 1000 then (\r. r 2) (f 5) else n) ((\a. (\k. k)) n (if n == 5 then (\x y. x + y) else (\x y. x * y + n)))"),
    ("q4-if-result", r"\n. (\h. if n == 1000 then (\r. r 2) (h 1) else n) (if n == 7 then (if n == 5 then (\x y. x + y) else (\x y. x * y + n)) else (\x y. x - y))"),
    ("q5-rec-value", r"\n. (\v. if n == 1000 then (\r. r 2) (v 1) else n) (rec f a b = if a <= 0 then b else f (a - 1) (b + n))"),
    ("q6-pap-3-to-2", r"\n. (\g. if n == 1000 then (\r. r 2) (g 1) else n) ((\a b c. a * b + c + n) (n * n))"),
    ("q7-swapped-vars-wellTyped", r"\n. (\g h. if n == 1000 then (\r. r 2) (g 1) else h 1 2) (if n == 5 then (\x y. x + y) else (\x y. x * y + n)) (\x. \y. x + y)"),
    ("q8-captured-in-rec-loop", r"\n. (rec f k g = if k <= 0 then (if n == 1000 then (\r. r 2) (g 1) else n) else f (k - 1) g) 3 (if n == 5 then (\x y. x + y) else (\x y. x * y + n))"),
    ("r1-nocapture-if-value", r"\n. (\g. if n == 1000 then (\r. r 2) (g 1) else n) (if n == 5 then (\x y. x + y) else (\x y. x * y))"),
    ("r2-nocapture-capture-call", r"\n. (\g. (\k. if n == 1000 then (\r. r 2) (g k) else n) 1) (if n == 5 then (\x y. x + y) else (\x y. x * y))"),
    ("r3-nocapture-rec-values", r"\n. (\v. if n == 1000 then (\r. r 2) (v 1) else n) (if n == 5 then (rec f a b = a + b) else (rec f a b = a - b))"),
    ("r4-rec-loop-with-hole", r"\n. (rec f k m = if k <= 0 then 0 else (if m == 1000 then (\g. (\r. r 2) (g 1)) (if m == 5 then (\x y. x + y) else (\x y. x * y)) else m) + f (k - 1) m) 3 n"),
];

#[test]
#[ignore = "prints one line per shape; run by name"]
fn closure_widths_agree_along_every_flow_probe() {
    std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(|| {
        for &(name, src) in SHAPES {
            let mut s = TermStore::new();
            let Some(h) = crate::lang::syntax::parse(&mut s, src).ok() else { println!("S2 {name} PARSE-FAIL {src}"); continue };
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
