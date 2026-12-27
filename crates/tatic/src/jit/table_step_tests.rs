//! An engine built with laws (`JitEngine::with_laws`): the specialiser's table step reaches the installed code, and
//! never an ill-typed term. The laws here are written by hand (`laws_of`); the gate's own are in `gate/law/tests.rs`.

use crate::jit::JitEngine;
use crate::jit::compile::compile_specialised;
use crate::lang::eval::apply_term;
use crate::lang::term::TermStore;
use crate::support::samples::source;
use crate::testing::on_big_thread;
use crate::testing::test_corpus::laws_of;
use crate::verify::spec_check::Laws;

const XOR_LAW: (&str, &str) = ("(lam (x y) (xor (xor x y) y))", "(lam (x y) x)");

#[test]
fn an_engine_under_a_law_installs_the_stepped_form() {
    on_big_thread(|| {
        let mut s = TermStore::new();
        let h = source(&mut s, "(lam (a b) (xor (xor a b) b))");
        let mut engine = JitEngine::with_laws(laws_of(&[XOR_LAW]));
        assert_eq!(engine.apply(&s, h, &[3, 5]), Ok(3));
        assert!(engine.is_kernel_verified(h, 2));
        let ins = |laws: &Laws| {
            let c = compile_specialised(&s, h, 2, laws).expect("compiles");
            let mut n = 0;
            c.frag.records().iter().flatten().for_each(|r| tatic_wasm::machine::visit_ins(&r.code, &mut |_| n += 1));
            n
        };
        let (with, without) = (ins(engine.laws()), ins(&Laws::default()));
        assert!(with < without, "{with} instructions under the law, {without} without");
    });
}

#[test]
fn a_table_step_never_installs_an_ill_typed_term() {
    // The stepped form `(add (f 1) f)` uses `f` as a closure and as a number. The source is ill typed with or without
    // the law, so this pins only that the law does not get it installed.
    on_big_thread(|| {
        let mut s = TermStore::new();
        let h = source(&mut s, "(lam (f y) (add (f 1) (xor (xor f y) y)))");
        assert!(crate::verify::typing::well_typed(&s, h, 2).is_none());
        let laws = laws_of(&[XOR_LAW]);
        let (a_store, a) = crate::verify::spec_check::applied(&s, h, 2).expect("closed");
        let taken = crate::jit::specialise::specialise(&a_store, a, &laws).trace;
        assert!(taken.iter().any(|t| matches!(t.kind, crate::verify::spec_check::Kind::Table { .. })), "the specialiser takes the step");
        let mut engine = JitEngine::with_laws(laws);
        assert_eq!(engine.apply(&s, h, &[3, 5]), apply_term(&s, h, &[3, 5]));
        assert_eq!(engine.stats.compiled, 0);
        assert!(!engine.is_kernel_verified(h, 2));
    });
}
