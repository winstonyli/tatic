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

/// The measurement of the class table step (`docs/tier-cycle/README.md` indexes its finding): the 25 routines
/// installed twice, without laws and under the laws the proposer gets the gate to accept from church-bv's class
/// table. It prints one `ROUTINE` row per routine and arm (installed, the entry's instructions at any depth, the laws
/// taken) and one `LAW` row per offer (the gate's work or its refusal), then the two totals.
#[test]
#[ignore]
fn the_hd_routines_with_and_without_the_table_step() {
    use crate::testing::law_proposer::{hd_routines, propose};
    use crate::verify::spec_check::{Kind, Laws, applied};
    on_big_thread(|| {
        let (names, terms): (Vec<_>, Vec<_>) = hd_routines().into_iter().map(|(name, s, h, n)| (name, (s, h, n))).unzip();
        assert_eq!(names.len(), 25);
        let start = Instant::now();
        let (laws, offers) = propose(&terms, &|t| church_bv::class_laws::representative(t), &|l, r| church_bv::class_laws::prove_at_64(l, r));
        println!("PROPOSED\t{} offers\t{} laws\t{} ms", offers.len(), laws.iter().count(), start.elapsed().as_millis());
        for o in &offers {
            let answer = match &o.answer {
                Ok(w) => w.to_string(),
                Err(e) => format!("{e:?}").chars().take(60).collect(),
            };
            println!("LAW\t{}\t{}\t{}\t{}\t{answer}", o.lhs, o.rhs, o.church.0, o.church.1);
        }
        let (mut failed, mut totals) = (Vec::new(), [0usize; 2]);
        for (arm, (label, laws)) in [("off", Laws::default()), ("on", laws)].into_iter().enumerate() {
            let mut jit = JitEngine::with_laws(laws);
            for (name, (s, h, arity)) in names.iter().zip(&terms) {
                let wrong = tuples(*arity).into_iter().find(|args| jit.apply(s, *h, args) != apply_term(s, *h, args));
                let installed = jit.is_kernel_verified(*h, *arity);
                let c = crate::jit::compile::compile_specialised(s, *h, *arity, jit.laws()).expect("an installed routine compiles");
                assert_eq!(c.frag.records().iter().flatten().count(), 1, "{label} {name}: the module has a function beside its entry");
                let mut ins = 0;
                tatic_wasm::machine::visit_ins(&c.frag.entry().code, &mut |_| ins += 1);
                totals[arm] += ins;
                let (a_store, a) = applied(s, *h, *arity).expect("a routine is closed");
                let taken: Vec<String> = crate::jit::specialise::specialise(&a_store, a, jit.laws())
                    .trace
                    .iter()
                    .filter_map(|t| match t.kind {
                        Kind::Table { lhs, .. } => Some(crate::lang::syntax::print(jit.laws().store(), lhs)),
                        _ => None,
                    })
                    .collect();
                println!("ROUTINE\t{label}\t{name}\t{installed}\t{ins}\t{}", taken.join(";"));
                if wrong.is_some() || !installed {
                    failed.push(format!("{label} {name}: installed {installed}, first differing tuple {wrong:?}"));
                }
            }
            assert_eq!(jit.stats.compiled, 25, "{label}: every routine is compiled once");
        }
        println!("TOTAL\toff\t{}\ton\t{}\t{} ms", totals[0], totals[1], start.elapsed().as_millis());
        assert!(failed.is_empty(), "{} routine arms not installed or wrong:\n{}", failed.len(), failed.join("\n"));
    });
}
