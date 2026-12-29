//! The named workload of the bit operators: each of the 25 Hacker's Delight routines of
//! `docs/corpora/hd-own/cases.txt`, read as source text (`crate::testing::hd_corpus`), is installed by the engine (the
//! gate accepts its wasm) and answers as the interpreter does on every tuple of edge words.

use std::time::Instant;

use super::*;
use crate::lang::eval::apply_term;
use crate::lang::term::TermStore;
use crate::testing::hd_corpus::routines;
use crate::testing::ir_fuzz::EDGES;
use crate::testing::on_big_thread;

/// Every tuple of `EDGES` of length `arity`.
fn tuples(arity: usize) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..arity {
        out = out.into_iter().flat_map(|t| EDGES.iter().map(move |e| [t.as_slice(), &[*e]].concat())).collect();
    }
    out
}

#[test]
fn the_hd_routines_install_and_agree_with_eval() {
    on_big_thread(|| {
        let all = routines();
        assert_eq!(all.len(), 25);
        let (mut failed, start) = (Vec::new(), Instant::now());
        for (name, text) in &all {
            let one = Instant::now();
            let mut s = TermStore::new();
            let h = crate::support::samples::source(&mut s, text);
            let arity = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
            let mut jit = JitEngine::new();
            let wrong = tuples(arity).into_iter().find(|args| jit.apply(&s, h, args) != apply_term(&s, h, args));
            let st = &jit.stats;
            let counts = (st.compiled, st.interpreted, st.verification_failures, st.declined_no_universal_proof, st.declined_ill_typed);
            let verified = jit.is_kernel_verified(h, arity);
            println!("{name}: {text}: {counts:?} verified {verified}, {} ms", one.elapsed().as_millis());
            if wrong.is_some() || counts != (1, 0, 0, 0, 0) || !verified {
                failed.push(format!("{name}: {text}: stats {counts:?}, verified {verified}, first differing tuple {wrong:?}"));
            }
        }
        println!("25 routines: {} ms", start.elapsed().as_millis());
        assert!(failed.is_empty(), "{} of 25 routines not installed or wrong:\n{}", failed.len(), failed.join("\n"));
    });
}
