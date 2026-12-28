//! A proposer that turns a class table into laws for the gate, for tests: it reads what the specialiser leaves of each
//! routine, asks the table for the representative of every operator subterm it can spell, and offers the gate each
//! pair whose right side is smaller, with church-bv as the prover. Nothing here is trusted: a table that lies yields
//! offers the gate refuses (`gate/law.rs#prove_law`). The table is a parameter, so a test can give it a lying one.

use hashbrown::HashSet;

use crate::gate::law::{LawRefusal, prove_law};
use crate::jit::compile::tree_size;
use crate::lang::term::{Hash, Term, TermStore};
use crate::support::samples::source;
use crate::testing::hd_corpus::prefix_over;
use crate::verify::spec_check::{Laws, applied};

/// A prover over church-bv's term text: a proof that the first term is the second, with its lemma table.
pub(crate) type Prover<'a> = &'a dyn Fn(&str, &str) -> Option<(tatic_kernel::Expr, Vec<(tatic_kernel::Expr, Option<tatic_kernel::Expr>)>)>;

/// One pair put to the gate.
pub(crate) struct Offer {
    /// The two sides as source text.
    pub lhs: String,
    pub rhs: String,
    /// The two sides as church-bv's term text: the left as asked of the table, the right its answer.
    pub church: (String, String),
    /// The gate's kernel work, or its refusal.
    pub answer: Result<u64, LawRefusal>,
}

/// An operator subterm in church-bv's term text, its leaves other than 0, -1 and 1 named `x y z` in order of first
/// occurrence (`leaves`). `None` on an operator the table lacks (`shl` and `shr_u` by the literal 1 only), a leaf that
/// is not a variable or a literal, a fourth leaf, or an operator on two literals: the specialiser folds that one
/// before a table step, and church-bv proves an operator term with no variable as the literal of its value, which is
/// the source's spelling only of a literal (`docs/tier-cycle/`, "The class table step (2026-12-27)").
fn spell(s: &TermStore, t: Hash, leaves: &mut Vec<Hash>) -> Option<String> {
    match *s.resolve(t) {
        Term::Lit(0) => Some("0".into()),
        Term::Lit(-1) => Some("-1".into()),
        Term::Lit(1) => Some("xor(-1, shl1(-1, 0))".into()),
        Term::Var(_) | Term::Lit(_) => {
            let j = leaves.iter().position(|l| *l == t).or_else(|| {
                leaves.push(t);
                (leaves.len() <= 3).then(|| leaves.len() - 1)
            })?;
            Some(["x", "y", "z"][j].into())
        }
        Term::Prim(_, a, b) if matches!((s.resolve(a), s.resolve(b)), (Term::Lit(_), Term::Lit(_))) => None,
        Term::Prim(op, a, b) => {
            let shift = |name: &str, leaves: &mut Vec<Hash>| matches!(s.resolve(b), Term::Lit(1)).then(|| spell(s, a, leaves)).flatten().map(|a| format!("{name}({a}, 0)"));
            match op.name() {
                "shl" => shift("shl1", leaves),
                "shr_u" => shift("shr1", leaves),
                name @ ("add" | "sub" | "and" | "or" | "xor" | "lt_u") => {
                    let (a, b) = (spell(s, a, leaves)?, spell(s, b, leaves)?);
                    Some(format!("{}({a}, {b})", if name == "lt_u" { "lt" } else { name }))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `t` of `from` rebuilt in `to` with leaf `j` of `leaves` as the `j`th of `k` binders, outermost first; the other
/// literals stay literals.
fn abstracted(from: &TermStore, to: &mut TermStore, t: Hash, leaves: &[Hash]) -> Hash {
    if let Some(j) = leaves.iter().position(|l| *l == t) {
        return to.var((leaves.len() - 1 - j) as u32);
    }
    match *from.resolve(t) {
        Term::Lit(v) => to.lit(v),
        Term::Prim(op, a, b) => {
            let (a, b) = (abstracted(from, to, a, leaves), abstracted(from, to, b, leaves));
            to.prim(op, a, b)
        }
        _ => unreachable!("a spelled subterm holds operators, variables and literals"),
    }
}

/// Every distinct operator node of `t`, children before parents.
fn operators(s: &TermStore, t: Hash, seen: &mut HashSet<Hash>, out: &mut Vec<Hash>) {
    if !seen.insert(t) {
        return;
    }
    for (c, _) in s.resolve(t).subterms() {
        operators(s, c, seen, out);
    }
    if matches!(s.resolve(t), Term::Prim(..)) {
        out.push(t);
    }
}

/// The laws the gate accepts out of `rep`'s answers on `routines` (each a term and its arity), with `prover` to back
/// each pair, and every offer made.
/// It specialises each applied routine under the laws so far, offers each new pair once, and repeats over all the
/// routines until a pass offers nothing, so a parent is looked up with its children as the specialiser leaves them.
pub(crate) fn propose(routines: &[(TermStore, Hash, usize)], rep: &dyn Fn(&str) -> Option<String>, prover: Prover) -> (Laws, Vec<Offer>) {
    let (mut laws, mut offers, mut asked) = (Laws::default(), Vec::new(), HashSet::new());
    loop {
        let before = offers.len();
        for (store, h, arity) in routines {
            let (s, a) = applied(store, *h, *arity).expect("a routine is closed");
            let sp = crate::jit::specialise::specialise(&s, a, &laws);
            let mut nodes = Vec::new();
            operators(&sp.store, sp.term, &mut HashSet::new(), &mut nodes);
            for node in nodes {
                let mut leaves = Vec::new();
                let Some(church_lhs) = spell(&sp.store, node, &mut leaves) else { continue };
                if leaves.is_empty() || !asked.insert(church_lhs.clone()) {
                    continue;
                }
                let Some(church_rhs) = rep(&church_lhs) else { continue };
                let k = leaves.len();
                let Ok(rhs_text) = prefix_over(&church_rhs, k) else { continue };
                let mut pair = TermStore::new();
                let rhs = source(&mut pair, &rhs_text);
                let rhs_body = (0..k).fold(rhs, |t, _| match *pair.resolve(t) {
                    Term::Abs(b) => b,
                    _ => unreachable!("`prefix_over` binds k variables"),
                });
                if tree_size(&pair, rhs_body) >= tree_size(&sp.store, node) {
                    continue;
                }
                let body = abstracted(&sp.store, &mut pair, node, &leaves);
                let lhs = (0..k).fold(body, |t, _| pair.abs(t));
                let answer = prove_law(&mut laws, &pair, lhs, rhs, |_| prover(&church_lhs, &church_rhs));
                offers.push(Offer { lhs: crate::lang::syntax::print(&pair, lhs), rhs: crate::lang::syntax::print(&pair, rhs), church: (church_lhs, church_rhs), answer });
            }
        }
        if offers.len() == before {
            return (laws, offers);
        }
    }
}

/// The 25 routines of `hd_corpus`, each parsed into a store of its own, with its arity.
pub(crate) fn hd_routines() -> Vec<(&'static str, TermStore, Hash, usize)> {
    crate::testing::hd_corpus::routines()
        .into_iter()
        .map(|(name, text)| {
            let mut s = TermStore::new();
            let h = source(&mut s, &text);
            let arity = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
            (name, s, h, arity)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::on_big_thread;

    fn routines() -> Vec<(TermStore, Hash, usize)> {
        hd_routines().into_iter().map(|(_, s, h, n)| (s, h, n)).collect()
    }

    /// The instructions of the entry `h` compiles to under `laws`.
    fn entry_ins(s: &TermStore, h: Hash, n: usize, laws: &Laws) -> usize {
        let c = crate::jit::compile::compile_specialised(s, h, n, laws).expect("a routine compiles");
        let mut count = 0;
        tatic_wasm::machine::visit_ins(&c.frag.entry().code, &mut |_| count += 1);
        count
    }

    #[test]
    fn an_operator_on_two_literals_is_not_spelt() {
        let spelt = |text: &str| {
            let mut s = TermStore::new();
            let mut t = source(&mut s, text);
            while let Term::Abs(b) = *s.resolve(t) {
                t = b;
            }
            spell(&s, t, &mut Vec::new())
        };
        assert_eq!(spelt("(lam (x y) (add 1 (add x y)))").as_deref(), Some("add(xor(-1, shl1(-1, 0)), add(x, y))"));
        for text in ["(lam (x y) (add (add 0 1) (add x y)))", "(lam (x y) (add (xor -1 (shl -1 1)) (add x y)))", "(lam (x) (add (add 2 3) x))", "(lam (x) (sub 0 -1))"] {
            assert_eq!(spelt(text), None, "{text}");
        }
    }

    #[test]
    fn a_lying_table_yields_no_law() {
        on_big_thread(|| {
            let routines = routines();
            let (laws, offers) = propose(&routines, &|_| Some("0".into()), &|l, r| church_bv::class_laws::prove_at_64(l, r));
            assert_eq!(laws.iter().count(), 0);
            assert!(!offers.is_empty());
            for o in &offers {
                assert!(o.answer.is_err(), "{} = {} was accepted", o.lhs, o.rhs);
            }
            // The same lie with a prover that backs it by the proof of the true pair: the kernel is what refuses.
            let honest = |l: &str, _: &str| church_bv::class_laws::prove_at_64(l, &church_bv::class_laws::representative(l)?);
            let (laws, offers) = propose(&routines, &|_| Some("0".into()), &honest);
            assert_eq!(laws.iter().count(), 0);
            let by_kernel = offers.iter().filter(|o| matches!(o.answer, Err(LawRefusal::Kernel(_)))).count();
            assert!(by_kernel >= 10, "{by_kernel} of {} offers reached the kernel", offers.len());
            for o in &offers {
                assert!(matches!(o.answer, Err(LawRefusal::Kernel(_) | LawRefusal::NoProof)), "{} = {}: {:?}", o.lhs, o.rhs, o.answer);
            }
            let (s, h, n) = &routines[0];
            assert_eq!(entry_ins(s, *h, *n, &laws), entry_ins(s, *h, *n, &Laws::default()));
        });
    }

    #[test]
    fn the_proposer_offers_only_smaller_true_pairs() {
        on_big_thread(|| {
            let (laws, offers) = propose(&routines(), &|t| church_bv::class_laws::representative(t), &|l, r| church_bv::class_laws::prove_at_64(l, r));
            let mut accepted = 0;
            for o in &offers {
                assert_eq!(church_bv::class_laws::representative(&o.church.0).as_deref(), Some(o.church.1.as_str()), "{}", o.lhs);
                if o.answer.is_err() {
                    continue;
                }
                accepted += 1;
                let mut s = TermStore::new();
                let (l, r) = (source(&mut s, &o.lhs), source(&mut s, &o.rhs));
                let body = |mut t: Hash| {
                    while let Term::Abs(b) = *s.resolve(t) {
                        t = b;
                    }
                    t
                };
                assert!(tree_size(&s, body(r)) < tree_size(&s, body(l)), "{} = {} is not smaller", o.lhs, o.rhs);
            }
            println!("PROPOSER {} offers, {accepted} accepted", offers.len());
            assert_eq!(laws.iter().count(), accepted);
        });
    }
}
