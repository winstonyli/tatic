//! An off-sample probe of the closure width rule (`ir::Module::flow_widths_agree`): 38 shapes where a closure of one
//! width may reach a call of another through a parameter, a capture, an `If` result, a loop-carried parameter or an
//! over-application. Each runs on 18 inputs (1000 is where the planted call is made) and must agree with `eval`. Run it by
//! name with `--ignored --nocapture`: one line per shape says whether it installed, and curried or flat.
use crate::jit::JitEngine;
use crate::lang::eval;
use crate::lang::term::TermStore;
use crate::proof::tests::gate_reach::SHAPES;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[test]
#[ignore = "prints one line per shape; run by name"]
fn closure_widths_agree_along_every_flow_probe() {
    std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(|| {
        for &(name, src, _) in SHAPES {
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
                        let unary = crate::jit::compile::build(ps, pt).map(|(m, ..)| m.unary());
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
