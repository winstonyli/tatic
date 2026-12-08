use super::*;

#[test]
pub fn laws_over_three_vectors_check_and_false_ones_fail() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        for n in [1usize, 3] {
            // bitwise (x ^ y) ^ z = x ^ (y ^ z)
            let (p, s) = bitwise_law_k(n, 3, &op(XOR, op(XOR, v(0), v(1)), v(2)), &op(XOR, v(0), op(XOR, v(1), v(2))));
            job.lemmas.ck(&format!("xor assoc at n={n}"), &p, &s);
            assert!(job.lemmas.holds(&bitwise_law_k(n, 3, &op(AND, v(0), v(2)), &op(OR, v(0), v(2))).0, &bitwise_law_k(n, 3, &op(AND, v(0), v(2)), &op(OR, v(0), v(2))).1).is_err());
            // add associativity over three vectors, and a non-law
            let (p, s) = rewrite_law(job, n, 3, &op(ADD, op(ADD, v(0), v(1)), v(2)), &op(ADD, v(0), op(ADD, v(1), v(2)))).expect("assoc");
            job.lemmas.ck(&format!("add assoc at n={n}"), &p, &s);
            let (p, s) = rewrite_law(job, n, 3, &op(ADD, op(ADD, v(2), v(0)), v(1)), &op(ADD, v(1), op(ADD, v(0), v(2)))).expect("comm+assoc");
            job.lemmas.ck(&format!("add comm assoc at n={n}"), &p, &s);
            assert!(rewrite_law(job, n, 3, &op(ADD, v(0), v(2)), &op(ADD, v(0), v(1))).is_none());
        }
    })
}

#[test]
pub fn rewrite_law_proves_add_conjectures_from_the_library_lemmas() {
    let job = &mut Job::new(Setup::process());
    let v = |i: usize| Term::v(i);
    let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
    let n = 4;
    for (name, t1, t2) in [
        ("or (add x 0) y = or y x", op(OR, op(ADD, v(0), Term::ZERO), v(1)), op(OR, v(1), v(0))),
        ("xor (add x y) y = xor y (add y x)", op(XOR, op(ADD, v(0), v(1)), v(1)), op(XOR, v(1), op(ADD, v(1), v(0)))),
        ("add (and x y) y = add y (and y x)", op(ADD, op(AND, v(0), v(1)), v(1)), op(ADD, v(1), op(AND, v(1), v(0)))),
    ] {
        let (p, s) = rewrite_law(job, n, 2, &t1, &t2).unwrap_or_else(|| panic!("{name}: no rewrite proof"));
        job.lemmas.ck(name, &p, &s);
    }
    // associativity instances, including one that needs reordering as well
    for (name, t1, t2) in [
        ("add (add x y) y = add x (add y y)", op(ADD, op(ADD, v(0), v(1)), v(1)), op(ADD, v(0), op(ADD, v(1), v(1)))),
        ("add (add y y) x = add (add x y) y", op(ADD, op(ADD, v(1), v(1)), v(0)), op(ADD, op(ADD, v(0), v(1)), v(1))),
    ] {
        let (p, s) = rewrite_law(job, n, 2, &t1, &t2).unwrap_or_else(|| panic!("{name}: no rewrite proof"));
        job.lemmas.ck(name, &p, &s);
    }
    // a false law is refused by the truth-table pre-check
    assert!(rewrite_law(job, n, 2, &op(ADD, v(0), v(1)), &op(ADD, v(0), v(0))).is_none());
}

#[test]
pub fn a_law_over_lemma_entries_checks_against_the_replayed_table() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let (p, s) = rewrite_law(job, 2, 3, &op(ADD, op(ADD, v(2), v(0)), v(1)), &op(ADD, v(1), op(ADD, v(0), v(2)))).expect("comm+assoc");
        assert!(!job.lemmas.table.globals.is_empty(), "no lemma was proved");
        assert!(check(&Ctx::new(), &p, &s).is_err(), "a proof citing lemma entries needs the table");
        job.lemmas.ck("over entries", &p, &s);
        // a machine proof's case lemmas are entries too
        let add = |a: Term, b: Term| op(ADD, a, b);
        let (pm, sm) = add_tree_law(job, 2, 3, &add(add(v(0), v(1)), v(2)), &add(v(0), add(v(1), v(2)))).expect("assoc3");
        assert!(check(&Ctx::new(), &pm, &sm).is_err(), "the machine proof's lemmas are not entries");
        job.lemmas.ck("machine over entries", &pm, &sm);
        // a lemma whose proof cites entries before it: a rule proved through a machine proof
        let before = job.lemmas.table.globals.len();
        let (l, r) = (add(op(SUB, v(0), v(1)), v(2)), add(op(SUB, v(2), v(1)), v(0)));
        let (pr, sr) = shared_lemma(job, "nested".into(), |job| prove_rule(job, 2, 3, &l, &r).expect("rule"));
        assert!(job.lemmas.table.globals.len() >= before + 2, "the rule's proof proved no lemma of its own");
        // every entry proves again from nothing, in order, to the same statement, and the laws check against that table
        let t = job.lemmas.replay().expect("replay");
        assert!(t.globals == job.lemmas.table.globals, "the replayed table differs");
        for (name, p, s) in [("law", &p, &s), ("machine", &pm, &sm), ("rule", &pr, &sr)] {
            t.check(p, s).unwrap_or_else(|e| panic!("{name} against the replayed table: {e}"));
        }
    })
}

#[test]
pub fn a_replay_refuses_a_lemma_loaded_without_its_proof() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (p, s) = (good_lit(2, 0), app(good_bv(2), lit(2, 0)));
        job.lemmas.prove("A", p, s);
        assert!(job.lemmas.replay().is_ok());
        job.lemmas.postulate(app(good_bv(3), lit(3, 0)));
        assert!(job.lemmas.replay().is_err_and(|e| e.contains("entry 1 is a postulate")));
    })
}

#[test]
pub fn carry_chain_builder_finds_the_constant_carry() {
    let v = |i: usize| Term::v(i);
    let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
    for n in [1usize, 2, 4] {
        for (name, t1, t2) in [
            ("add x (xor x -1) = -1", op(ADD, v(0), op(XOR, v(0), Term::ONES)), Term::ONES),
            ("add (xor -1 y) y = -1", op(ADD, op(XOR, Term::ONES, v(1)), v(1)), Term::ONES),
            ("add x 0 = x", op(ADD, v(0), Term::ZERO), v(0)),
            ("add (and x 0) y = y", op(ADD, op(AND, v(0), Term::ZERO), v(1)), v(1)),
        ] {
            let (p, s) = carry_chain_law(n, &t1, &t2).unwrap_or_else(|| panic!("{name}: no constant carry"));
            ck(&format!("{name} at n={n}"), &p, &s);
        }
        // no constant carry exists for these
        assert!(carry_chain_law(n, &op(ADD, v(0), v(1)), &op(ADD, v(1), v(0))).is_none());
        assert!(carry_chain_law(n, &op(ADD, v(0), Term::ONES), &v(0)).is_none());
    }
}

// ---- Searching for the carry-state encoding (search note sections 14 and 15). A sum tree of `c + 1` leaves (each
// leaf an add-free bitwise term over `k` vectors) is a ripple machine with `c` carries, one per `add` node. Two
// such sums agree if some encoding phi = (phi_1..phi_m) of the carry vector (m Boolean functions of the `c`
// carries) carries enough information: each side's output bit and next phi-values must be functions of (the `k`
// operand bits, phi(carries)), the same functions on both sides. `moore_encoding` computes the coarsest one by partition
// refinement; the proof is the associativity proof with the discovered phi in
// place of the hand-derived (xor, and) -- for a three-leaf sum, the total carry in binary.
