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

/// The measurement of the first-use substitution (`docs/tier-cycle/README.md` indexes its finding): every composition
/// `F(.., G(x ..), ..)` of two of the 25 routines, one per pair and argument position of `F`, 1,075 in all, through
/// the engine. It prints one `COMP` row each (the module's functions and instructions at any depth, and whether it
/// was installed and answered as `eval` on every tuple of edge words), then the totals, which it also asserts.
#[test]
#[ignore]
fn the_compositions_with_a_first_used_argument_substituted() {
    on_big_thread(|| {
        const V: [&str; 3] = ["x", "y", "z"];
        let all = routines();
        let arity = |text: &str| {
            let mut s = TermStore::new();
            let h = crate::support::samples::source(&mut s, text);
            crate::jit::shape::peel(&s, h).map_or(0, |p| p.0)
        };
        let arities: Vec<usize> = all.iter().map(|(_, text)| arity(text)).collect();
        // compositions, those of one function, the instructions on those, the instructions in all, not installed or wrong
        let (mut n, mut single, mut single_ins, mut total_ins, mut bad, start) = (0usize, 0usize, 0usize, 0usize, Vec::new(), Instant::now());
        for (f, (f_name, f_text)) in all.iter().enumerate() {
            for p in 0..arities[f] {
                for (g, (g_name, g_text)) in all.iter().enumerate() {
                    let inner = format!("({g_text} {})", V[..arities[g]].join(" "));
                    let args: Vec<&str> = (0..arities[f]).map(|j| if j == p { inner.as_str() } else { V[j] }).collect();
                    let text = format!("(lam (x y z) ({f_text} {}))", args.join(" "));
                    let mut s = TermStore::new();
                    let h = crate::support::samples::source(&mut s, &text);
                    let c = crate::jit::compile::compile_specialised(&s, h, 3).expect("a composition compiles");
                    let (mut fns, mut ins) = (0usize, 0usize);
                    for e in c.frag.records().into_iter().flatten() {
                        fns += 1;
                        tatic_wasm::machine::visit_ins(&e.code, &mut |_| ins += 1);
                    }
                    let mut jit = JitEngine::new();
                    let wrong = tuples(3).into_iter().find(|args| jit.apply(&s, h, args) != apply_term(&s, h, args));
                    let st = &jit.stats;
                    let counts = (st.compiled, st.interpreted, st.verification_failures, st.declined_no_universal_proof, st.declined_ill_typed);
                    let ok = wrong.is_none() && counts == (1, 0, 0, 0, 0) && jit.is_kernel_verified(h, 3);
                    println!("COMP\t{f_name}\t{p}\t{g_name}\t{fns}\t{ins}\t{ok}");
                    n += 1;
                    total_ins += ins;
                    if fns == 1 {
                        single += 1;
                        single_ins += ins;
                    }
                    if !ok {
                        bad.push(format!("{f_name} {p} {g_name}: stats {counts:?}, first differing tuple {wrong:?}"));
                    }
                }
            }
        }
        println!("TOTAL\tcompositions\t{n}\tone function\t{single}\tinstructions on those\t{single_ins}\tinstructions\t{total_ins}\tnot installed\t{}\t{} ms", bad.len(), start.elapsed().as_millis());
        assert!(bad.is_empty(), "{} compositions not installed or wrong:\n{}", bad.len(), bad.join("\n"));
        assert_eq!((n, single, single_ins, total_ins), (1075, 275, 3347, 16961));
    });
}
