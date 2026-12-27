//! The class table as a source of laws, over term text (the form `parse_term` reads and `Term::show` prints), so no
//! type of this crate crosses to a caller: only text and kernel terms do. A caller (tatic's tests) asks for a term's
//! representative, then for a proof at width 64 that the two are equal, and checks that proof itself: nothing
//! returned here is trusted. Both functions panic on text `parse_term` does not read.

use tatic_kernel::Expr;

use crate::classes::Classes;
use crate::job::{Job, Setup};
use crate::rewrite::{law_proof, parse_term};

/// The width the proofs are built at.
const N: usize = 64;

/// The representative of `term`'s class, when the table knows the class and the term is not its representative.
pub fn representative(term: &str) -> Option<String> {
    Classes::get().rep(&parse_term(term)).map(|r| r.show())
}

/// A closed proof at width 64 that `lhs` is `rhs` for all good words, with the lemma table it cites in order, each
/// entry a statement with its proof. The statement proved is `law_proof`'s: `Pi` over the `k` words (`x` outermost),
/// then their `GoodBv` premises, then the equation, `k` one more than `lhs`'s largest variable. `None` unless `rhs`
/// is the table's representative of `lhs` and that replacement has a proof at this width: no other pair is proved,
/// true or not. Each call runs a job of its own on an empty setup (no lemma cache), so the table is this proof's
/// alone and every entry has its proof. Call it inside a `tatic_kernel::scoped`, which the proof lives in.
pub fn prove_at_64(lhs: &str, rhs: &str) -> Option<(Expr, Vec<(Expr, Option<Expr>)>)> {
    let (l, r) = (parse_term(lhs), parse_term(rhs));
    let k = 1 + l.max_var();
    let mut job = Job::new(Setup::empty());
    job.lemmas.keep_proofs = true;
    let (rep, plan) = Classes::get().step(&mut job, N, k, &l)?;
    if rep != r {
        return None;
    }
    let (proof, _) = law_proof(&mut job, N, k, &l, &r, &plan);
    let lemmas = &job.lemmas;
    let table = lemmas.proofs.iter().enumerate().map(|(i, p)| (lemmas.table.globals[i].get(), p.as_ref().map(|p| p.get()))).collect();
    Some((proof, table))
}

#[cfg(test)]
mod tests {
    use super::*;
    use tatic_kernel::Postulates;

    /// `f` inside a `scoped`, on a thread with the checker's stack.
    fn checked(f: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(|| tatic_kernel::scoped(f)).unwrap().join().unwrap()
    }

    #[test]
    fn a_table_pair_proves_and_its_lemmas_replay() {
        checked(|| {
            let (proof, lemmas) = prove_at_64("add(xor(x, y), shl1(and(x, y), 0))", "add(x, y)").expect("the adder identity is a table step");
            let mut table = Postulates::new();
            for (i, (statement, lemma_proof)) in lemmas.into_iter().enumerate() {
                let lemma_proof = lemma_proof.unwrap_or_else(|| panic!("lemma {i} has no proof"));
                table.prove(statement, lemma_proof).unwrap_or_else(|e| panic!("lemma {i}: {e}"));
            }
            table.infer(&proof).expect("the proof checks under its replayed table");
        });
    }

    #[test]
    fn a_false_pair_has_no_proof() {
        // `x`, not `y`, is the representative: the guard on the representative, not the kernel, answers here.
        checked(|| assert!(prove_at_64("xor(xor(x, y), y)", "y").is_none()));
    }

    #[test]
    fn the_representative_is_the_tables() {
        assert_eq!(representative("xor(xor(x, y), y)"), Some("x".into()));
        assert_eq!(representative("x"), None);
    }
}
