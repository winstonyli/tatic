use super::*;
use crate::support::samples::source;
use crate::testing::on_big_thread;

const XOR: (&str, &str) = ("(lam (x y) (xor (xor x y) y))", "(lam (x y) x)");

/// The two sides, parsed into a store of their own.
fn pair((l, r): (&str, &str)) -> (TermStore, Hash, Hash) {
    let mut s = TermStore::new();
    let (l, r) = (source(&mut s, l), source(&mut s, r));
    (s, l, r)
}

#[test]
fn a_pair_of_no_shape_is_refused() {
    on_big_thread(|| {
        let (s, l, r) = pair(("(lam (x) x)", "(lam (x) x)"));
        let mut laws = Laws::default();
        let got = prove_law(&mut laws, &s, l, r, |_| panic!("the prover is not asked about a pair of no shape"));
        assert_eq!(got, Err(LawRefusal::Shape("the lhs body is not an operator")));
        assert_eq!(laws.iter().count(), 0);
    });
}

#[test]
fn a_partial_operator_is_refused_before_the_prover_runs() {
    on_big_thread(|| {
        let mut laws = Laws::default();
        // The kernel would accept this pair: `div`'s circuit is total where `eval` fails.
        for (sides, name) in [(("(lam (x y) (sub (div x y) (div x y)))", "(lam (x y) 0)"), "div"), (("(lam (x y) (and (add x y) 0))", "(lam (x y) (mod 0 1))"), "mod")] {
            let (s, l, r) = pair(sides);
            let mut asked = false;
            let got = prove_law(&mut laws, &s, l, r, |_| {
                asked = true;
                None
            });
            assert_eq!(got, Err(LawRefusal::Partial(name)));
            assert!(!asked, "{name}: the prover ran");
        }
        assert_eq!(laws.iter().count(), 0);
    });
}

#[test]
fn no_proof_is_refused() {
    on_big_thread(|| {
        let (s, l, r) = pair(XOR);
        let mut laws = Laws::default();
        assert_eq!(prove_law(&mut laws, &s, l, r, |_| None), Err(LawRefusal::NoProof));
        assert_eq!(laws.iter().count(), 0);
    });
}

#[test]
fn the_statement_is_a_closed_type() {
    // A refusal below must be the proof's: the statement itself is well formed, at one, two and three variables.
    on_big_thread(|| {
        for sides in [("(lam (x) (sub -1 x))", "(lam (x) (xor x -1))"), XOR, ("(lam (x y z) (or (and x y) (and x z)))", "(lam (x y z) (and x (or y z)))")] {
            let (s, l, r) = pair(sides);
            let mut asked = false;
            let got = prove_law(&mut Laws::default(), &s, l, r, |statement| {
                asked = true;
                let sort = Postulates::new().infer(statement).unwrap_or_else(|e| panic!("{sides:?}: the statement is ill-typed: {e}"));
                assert!(matches!(Postulates::new().infer(&sort), Ok(_)), "{sides:?}: the statement's type has a type");
                assert_eq!(statement.loose(), 0, "{sides:?}: the statement is closed");
                None
            });
            assert!(asked && got == Err(LawRefusal::NoProof), "{sides:?}: {got:?}");
        }
    });
}

#[test]
fn a_bogus_proof_is_refused() {
    on_big_thread(|| {
        let (s, l, r) = pair(XOR);
        let mut laws = Laws::default();
        // A closed, well-typed term that proves nothing: a word.
        let got = prove_law(&mut laws, &s, l, r, |_| Some((lit(64, 0), vec![])));
        assert!(matches!(got, Err(LawRefusal::Kernel(_))), "{got:?}");
        assert_eq!(laws.iter().count(), 0);
    });
}

#[test]
fn a_lemma_with_no_proof_is_refused() {
    on_big_thread(|| {
        let (s, l, r) = pair(XOR);
        let mut laws = Laws::default();
        // The law itself as a lemma with no proof, and a proof that only cites it: it would check if the table took
        // an entry on trust.
        let got = prove_law(&mut laws, &s, l, r, |statement| Some((Postulates::new().get(0), vec![(statement.clone(), None)])));
        let Err(LawRefusal::Kernel(why)) = got else { panic!("{got:?}") };
        assert_eq!(why, "lemma 0: no proof");
        assert_eq!(laws.iter().count(), 0);
    });
}
