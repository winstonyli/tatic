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

#[test]
fn a_lemma_with_a_wrong_proof_is_refused() {
    on_big_thread(|| {
        let (s, l, r) = pair(XOR);
        let mut laws = Laws::default();
        // As above, but the lemma comes with a proof: a word, which proves nothing. A table that only asked for a
        // proof to be present would take the entry.
        let got = prove_law(&mut laws, &s, l, r, |statement| Some((Postulates::new().get(0), vec![(statement.clone(), Some(lit(64, 0)))])));
        let Err(LawRefusal::Kernel(why)) = got else { panic!("{got:?}") };
        assert!(why.starts_with("lemma 0:") && why != "lemma 0: no proof", "{why}");
        assert_eq!(laws.iter().count(), 0);
    });
}

/// A law's left side for church-bv to back: as source text, as church-bv's term text, and its binder count.
struct Row {
    name: &'static str,
    k: usize,
    prefix: &'static str,
    church: &'static str,
}

/// The laws the gate must accept with church-bv as its prover. Each right side is the class table's representative of
/// the left, asked at run time. `lt_row` is the eighth.
const MUST_ACCEPT: [Row; 7] = [
    Row { name: "adder identity", k: 2, prefix: "(lam (x y) (add (xor x y) (shl (and x y) 1)))", church: "add(xor(x, y), shl1(and(x, y), 0))" },
    Row { name: "literals 1, -1", k: 1, prefix: "(lam (x) (add x 1))", church: "add(x, xor(-1, shl1(-1, 0)))" },
    Row { name: "literals 0, -1, 1", k: 1, prefix: "(lam (x) (add (xor x -1) 1))", church: "add(xor(x, -1), xor(-1, shl1(-1, 0)))" },
    Row { name: "and", k: 2, prefix: "(lam (x y) (and x (xor y -1)))", church: "and(x, xor(y, -1))" },
    Row { name: "or, three variables", k: 3, prefix: "(lam (x y z) (or (and x y) (and x z)))", church: "or(and(x, y), and(x, z))" },
    Row { name: "xor, drops a binder", k: 2, prefix: "(lam (x y) (xor (xor x y) y))", church: "xor(xor(x, y), y)" },
    Row { name: "one variable", k: 1, prefix: "(lam (x) (sub -1 x))", church: "sub(-1, x)" },
];
/// Left sides holding `lt`, in the order tried: the first with a representative is the `lt_u` row.
const LT_CANDIDATES: [(&str, usize); 3] = [("lt(x, x)", 1), ("lt(x, 0)", 1), ("and(lt(x, y), lt(y, x))", 2)];
const SHIFT_OF_A_RESULT: Row = Row { name: "shr_u of a result", k: 2, prefix: "(lam (x y) (add (shr_u (xor x y) 1) 0))", church: "add(shr1(xor(x, y), 0), 0)" };
/// Laws that shift a bare variable, which the rows and church-bv spell apart: accepted through church-bv's bridge
/// (`crates/church-bv/src/class_laws.rs`), and with none refused or accepted at over a million work
/// (`docs/tier-cycle/`, "The class table step (2026-12-27)").
const SHIFT_OF_A_VARIABLE: [Row; 6] = [
    Row { name: "shr_u of a bare variable", k: 1, prefix: "(lam (x) (add (shr_u x 1) 0))", church: "add(shr1(x, 0), 0)" },
    Row { name: "doubling", k: 1, prefix: "(lam (x) (add x x))", church: "add(x, x)" },
    Row { name: "a shift of a shift", k: 1, prefix: "(lam (x) (add (add x x) (add x x)))", church: "add(add(x, x), add(x, x))" },
    Row { name: "a shift under sub", k: 1, prefix: "(lam (x) (sub (shl x 1) x))", church: "sub(shl1(x, 0), x)" },
    Row { name: "a shift under sub of add", k: 2, prefix: "(lam (x y) (sub (add (shl x 1) y) x))", church: "sub(add(shl1(x, 0), y), x)" },
    Row { name: "two shifts under sub", k: 1, prefix: "(lam (x) (sub (shl (shl x 1) 1) x))", church: "sub(shl1(shl1(x, 0), 0), x)" },
];

/// A pair to offer the gate: both sides as source text, and as the text church-bv proves.
struct Offer {
    sides: (String, String),
    church: (&'static str, String),
}

/// `church`'s representative, with both spellings of the pair; `None` when the table has none.
fn offer_of(prefix: String, church: &'static str, k: usize) -> Option<Offer> {
    let rep = church_bv::class_laws::representative(church)?;
    let rhs = crate::testing::hd_corpus::prefix_over(&rep, k).unwrap_or_else(|e| panic!("{church} = {rep}: {e}"));
    Some(Offer { sides: (prefix, rhs), church: (church, rep) })
}

fn offer(row: &Row) -> Option<Offer> {
    offer_of(row.prefix.into(), row.church, row.k)
}

/// The `lt_u` row: the first candidate the table has a representative for.
fn lt_offer() -> Option<Offer> {
    LT_CANDIDATES.iter().find_map(|(church, k)| offer_of(crate::testing::hd_corpus::prefix_over(church, *k).expect("a candidate reads"), church, *k))
}

/// The eight must-accept offers, by name; a row with no representative is `None`.
fn must_accept() -> Vec<(&'static str, Option<Offer>)> {
    MUST_ACCEPT.iter().map(|row| (row.name, offer(row))).chain([("lt_u", lt_offer())]).collect()
}

/// The cost run's fifteen rows: every law these tests require accepted.
fn accepted() -> impl Iterator<Item = (&'static str, Option<Offer>)> {
    must_accept().into_iter().chain([(SHIFT_OF_A_RESULT.name, offer(&SHIFT_OF_A_RESULT))]).chain(SHIFT_OF_A_VARIABLE.iter().map(|row| (row.name, offer(row))))
}

/// `o` put to the gate under `budget`, church-bv its prover.
fn put(budget: u64, laws: &mut Laws, o: &Offer) -> Result<u64, LawRefusal> {
    let (s, l, r) = pair((&o.sides.0, &o.sides.1));
    prove_law_within(budget, laws, &s, l, r, |_| church_bv::class_laws::prove_at_64(o.church.0, &o.church.1))
}

/// The cost run (`docs/runs/`, v17_law_costs.txt): one `COST` line per row, tab-separated: name, the pair, binders,
/// lemmas, the prover's kernel work and ms (a fresh job's), the lemmas' replay work alone, the gate's work (replay and
/// check together) or its refusal, and the gate's ms (the replay-alone pass included).
#[test]
#[ignore]
fn law_costs_at_64() {
    on_big_thread(|| {
        let t0 = std::time::Instant::now();
        church_bv::class_laws::representative("x");
        println!("COST\tclass table built in {} ms", t0.elapsed().as_millis());
        for (name, o) in accepted() {
            let Some(o) = o else {
                println!("COST\t{name}\tno representative");
                continue;
            };
            let (s, l, r) = pair((&o.sides.0, &o.sides.1));
            let (mut lemmas, mut build, mut build_ms, mut replay) = (0, 0, 0, 0);
            let t = std::time::Instant::now();
            let got = prove_law_within(1 << 26, &mut Laws::default(), &s, l, r, |_| {
                let (w0, t0) = (work(), std::time::Instant::now());
                let got = church_bv::class_laws::prove_at_64(o.church.0, &o.church.1);
                (build, build_ms) = (work() - w0, t0.elapsed().as_millis());
                if let Some((_, table)) = &got {
                    lemmas = table.len();
                    let (w1, mut alone) = (work(), Postulates::new());
                    for (statement, proof) in table {
                        alone.prove(statement.clone(), proof.clone().expect("a fresh job proves every lemma")).expect("a lemma replays");
                    }
                    replay = work() - w1;
                }
                got
            });
            let gate = match &got {
                Ok(w) => w.to_string(),
                Err(e) => format!("{e:?}").chars().take(120).collect(),
            };
            println!("COST\t{name}\t{} = {}\t{}\t{lemmas}\t{build}\t{build_ms}\t{replay}\t{gate}\t{}", o.sides.0, o.sides.1, k_of(&o), t.elapsed().as_millis() - build_ms);
        }
    });
}

/// The binders of an offer's left side.
fn k_of(o: &Offer) -> usize {
    o.sides.0["(lam (".len()..].split(')').next().expect("a binder list").split(' ').count()
}

#[test]
fn the_cap_follows_its_rule() {
    on_big_thread(|| {
        let work_of = |(name, o): (&str, Option<Offer>)| {
            let o = o.unwrap_or_else(|| panic!("{name}: the table has no representative"));
            put(1 << 26, &mut Laws::default(), &o).unwrap_or_else(|e| panic!("{name}: {e:?}"))
        };
        let largest = accepted().map(work_of).max().expect("fifteen rows");
        assert_eq!(MAX_LAW_WORK, (2 * largest).next_power_of_two(), "the largest law costs {largest}");
    });
}

#[test]
fn the_stage_b_laws_are_accepted_under_the_cap() {
    on_big_thread(|| {
        let mut laws = Laws::default();
        for (name, o) in must_accept() {
            let o = o.unwrap_or_else(|| panic!("{name}: the table has no representative"));
            let got = put(MAX_LAW_WORK, &mut laws, &o);
            assert!(matches!(got, Ok(w) if w <= MAX_LAW_WORK), "{name}: {got:?}");
        }
        assert_eq!(laws.iter().count(), 8);
    });
}

#[test]
fn a_shift_of_a_result_is_as_recorded() {
    // Recorded in the cost run's file: accepted under the cap.
    on_big_thread(|| {
        let o = offer(&SHIFT_OF_A_RESULT).expect("the table has a representative");
        let got = put(MAX_LAW_WORK, &mut Laws::default(), &o);
        println!("SHIFT_OF_A_RESULT {} = {}: {got:?}", o.sides.0, o.sides.1);
        assert!(matches!(got, Ok(w) if w <= MAX_LAW_WORK), "{got:?}");
    });
}

#[test]
fn a_shift_of_a_bare_variable_is_accepted_under_the_cap() {
    on_big_thread(|| {
        let mut laws = Laws::default();
        for row in &SHIFT_OF_A_VARIABLE {
            let o = offer(row).unwrap_or_else(|| panic!("{}: the table has no representative", row.name));
            let got = put(MAX_LAW_WORK, &mut laws, &o);
            println!("SHIFT_OF_A_VARIABLE {} = {}: {got:?}", o.sides.0, o.sides.1);
            // The cap is under a tenth of the cheapest acceptance with no bridge: the check converts nothing across a shift.
            assert!(matches!(got, Ok(w) if w <= MAX_LAW_WORK), "{}: {got:?}", row.name);
        }
        assert_eq!(laws.iter().count(), 6);
    });
}

#[test]
fn a_literal_church_bv_has_no_leaf_for_is_accepted_cheaply() {
    on_big_thread(|| {
        let mut laws = Laws::default();
        for row in &MUST_ACCEPT[1..3] {
            let o = offer(row).unwrap_or_else(|| panic!("{}: the table has no representative", row.name));
            let got = put(MAX_LAW_WORK, &mut laws, &o);
            println!("LITERAL {} = {}: {got:?}", o.sides.0, o.sides.1);
            // Under a sixth of the cheaper acceptance when the check computed the literal 1 under the adder (632,660).
            assert!(matches!(got, Ok(w) if w < 100_000), "{}: {got:?}", row.name);
        }
        assert_eq!(laws.iter().count(), 2);
    });
}

#[test]
fn the_gate_refuses_what_the_church_prover_cannot_back() {
    on_big_thread(|| {
        let mut laws = Laws::default();
        // A false pair, offered the proof of the true one.
        let (s, l, r) = pair(("(lam (x y) (xor (xor x y) y))", "(lam (x y) y)"));
        let got = prove_law(&mut laws, &s, l, r, |_| church_bv::class_laws::prove_at_64("xor(xor(x, y), y)", "x"));
        assert!(matches!(got, Err(LawRefusal::Kernel(_))), "a false pair: {got:?}");
        // A true pair under a cap too low for it.
        let adder = offer(&MUST_ACCEPT[0]).expect("the table has a representative");
        assert_eq!(put(1 << 12, &mut laws, &adder), Err(LawRefusal::OverWork));
        // A true pair with its first lemma's proof taken away.
        let (s, l, r) = pair((&adder.sides.0, &adder.sides.1));
        let got = prove_law(&mut laws, &s, l, r, |_| {
            let (proof, mut table) = church_bv::class_laws::prove_at_64(adder.church.0, &adder.church.1)?;
            table.first_mut().expect("the adder identity cites a lemma").1 = None;
            Some((proof, table))
        });
        let Err(LawRefusal::Kernel(why)) = got else { panic!("a lemma with no proof: {got:?}") };
        assert_eq!(why, "lemma 0: no proof");
        assert_eq!(laws.iter().count(), 0);
    });
}
