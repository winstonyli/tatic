use super::*;

#[test]
pub fn state_encoding_search_proves_three_leaf_sum_laws() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |a: Term, b: Term| Term::op(ADD, a, b);
        for n in [1usize, 2, 4] {
            for (name, t1, t2) in [
                ("add (add x y) y = add x (add y y)", op(op(v(0), v(1)), v(1)), op(v(0), op(v(1), v(1)))),
                ("add (add y y) -1 = add y (add y -1)", op(op(v(1), v(1)), Term::ONES), op(v(1), op(v(1), Term::ONES))),
                ("add (add x -1) -1 = add x (add -1 -1)", op(op(v(0), Term::ONES), Term::ONES), op(v(0), op(Term::ONES, Term::ONES))),
            ] {
                if n == 1 {
                    let e = moore_encoding(&Machine::parse(&t1).unwrap(), &Machine::parse(&t2).unwrap(), 2).unwrap();
                    println!("ENCODING {name}: {} phi bits, phi1 {:?}", e.phi[0].len(), e.phi[0]);
                }
                let (p, s) = add_tree_law(job, n, 2, &t1, &t2).unwrap_or_else(|| panic!("{name}: no encoding"));
                job.lemmas.ck(&format!("{name} at n={n}"), &p, &s);
            }
            // a false law has no encoding
            assert!(add_tree_law(job, n, 2, &op(op(v(0), v(1)), v(1)), &op(v(0), op(v(0), v(0)))).is_none());
        }
    })
}

/// tree_proof's terms, its lemmas' statements and bodies, and its shared_lemma keys, pinned across the StepProof extraction
/// (w1 step 3). Each law gets a fresh Job, so its table holds its own lemmas alone.
#[test]
fn tree_proof_terms_are_pinned() {
    let v = |i: usize| Term::v(i);
    let op = |a: Term, b: Term| Term::op(ADD, a, b);
    let laws = [ // the three of state_encoding_search_proves_three_leaf_sum_laws
        (op(op(v(0), v(1)), v(1)), op(v(0), op(v(1), v(1)))),
        (op(op(v(1), v(1)), Term::ONES), op(v(1), op(v(1), Term::ONES))),
        (op(op(v(0), Term::ONES), Term::ONES), op(v(0), op(Term::ONES, Term::ONES))),
    ];
    let mut pin = vec![];
    for (t1, t2) in laws {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            let (p, s) = add_tree_law(job, 4, 2, &t1, &t2).unwrap();
            let mut bound: Vec<(String, (usize, u128))> =
                job.lemmas.bound.iter().map(|(k, (_, s))| (k.clone(), tatic_kernel::term_sizes(&s.get()))).collect();
            bound.sort();
            job.lemmas.replay().and_then(|t| t.check(&p, &s)).expect("the proof against the replayed table");
            println!("PIN outer {:?} statements {bound:?}", tatic_kernel::term_sizes(&p));
            // FNV-1a over the sorted keys and their statements' sizes: a stable digest, unlike std's DefaultHasher
            let digest = format!("{bound:?}").bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
            pin.push((tatic_kernel::term_sizes(&p), bound.len(), digest));
        })
    }
    // sizes recorded at 05f2ea6, before the extraction; digests at its key format, which the extraction kept byte for byte.
    // Laws 2 and 3 re-pinned at l3 and its reachable-only classes: a side over `-1` reaches only some carry vectors, so
    // it is guarded (with `absurd` and a preservation lemma); law 1 reaches every vector and kept its terms
    assert_eq!(pin, vec![
        ((2396, 1447648), 6, 11236109484798696133),
        ((2412, 1381952), 8, 7341305222612602438),
        ((2361, 1445120), 8, 11138411357742404317),
    ]);
}

#[test]
pub fn state_encoding_search_handles_bitwise_leaves_three_vectors_and_four_leaves() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let add = |a: Term, b: Term| op(ADD, a, b);
        for n in [1usize, 2, 4] {
            // x & y + x | y = x + y: the leaves are bitwise terms
            let t1 = add(op(AND, v(0), v(1)), op(OR, v(0), v(1)));
            let t2 = add(v(0), v(1));
            let (p, s) = add_tree_law(job, n, 2, &t1, &t2).expect("and+or");
            job.lemmas.ck(&format!("and+or at n={n}"), &p, &s);
            // associativity over three vectors, found by search
            let (p, s) = add_tree_law(job, n, 3, &add(add(v(0), v(1)), v(2)), &add(v(0), add(v(1), v(2)))).expect("assoc3");
            job.lemmas.ck(&format!("assoc over x y z at n={n}"), &p, &s);
            // four leaves (three carries, two-bit total carry): (((x+y)+z)+x) = (x+(y+(z+x)))
            let l = add(add(add(v(0), v(1)), v(2)), v(0));
            let r = add(v(0), add(v(1), add(v(2), v(0))));
            let (p, s) = add_tree_law(job, n, 3, &l, &r).expect("four leaves");
            job.lemmas.ck(&format!("four leaves at n={n}"), &p, &s);
            // false laws have no encoding
            assert!(add_tree_law(job, n, 3, &l, &add(v(0), add(v(1), add(v(2), v(2))))).is_none());
            assert!(add_tree_law(job, n, 2, &t1, &add(v(0), v(0))).is_none());
        }
    })
}

#[test]
pub fn symmetric_encoding_handles_unequal_carry_counts_bare_leaves_and_five_leaves() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let add = |a: Term, b: Term| op(ADD, a, b);
        for n in [1usize, 2, 4] {
            // one add against two: the zero leaf adds a carry that never fires
            let (p, s) = add_tree_law(job, n, 2, &add(v(1), Term::ONES), &add(Term::ONES, add(v(1), Term::ZERO))).expect("unequal counts");
            job.lemmas.ck(&format!("y + -1 = -1 + (y + 0) at n={n}"), &p, &s);
            // a bare leaf is a sum with no carries
            let (p, s) = add_tree_law(job, n, 2, &v(1), &add(v(1), Term::ZERO)).expect("bare leaf");
            job.lemmas.ck(&format!("y = y + 0 at n={n}"), &p, &s);
            let (p, s) = add_tree_law(job, n, 2, &op(XOR, v(0), Term::ONES), &add(op(XOR, v(0), Term::ONES), Term::ZERO)).expect("bare bitwise leaf");
            job.lemmas.ck(&format!("x^-1 = (x^-1) + 0 at n={n}"), &p, &s);
            assert!(add_tree_law(job, n, 2, &v(1), &add(v(1), Term::ONES)).is_none());
            // five leaves, four carries
            let l = add(add(add(add(v(0), v(1)), v(2)), v(0)), v(1));
            let r = add(v(0), add(v(1), add(v(2), add(v(0), v(1)))));
            let (p, s) = add_tree_law(job, n, 3, &l, &r).expect("five leaves");
            job.lemmas.ck(&format!("five leaves at n={n}"), &p, &s);
            assert!(add_tree_law(job, n, 3, &l, &add(v(0), add(v(1), add(v(2), add(v(0), v(0)))))).is_none());
            assert!(add_tree_law(job, n, 2, &add(v(1), Term::ONES), &add(v(0), add(v(1), Term::ZERO))).is_none());
        }
    })
}

#[test]
pub fn sub_computes_is_good_and_its_laws_are_found_by_the_encoding_search() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        // computes: a - b mod 2^n on all pairs at n = 3
        let n = 3;
        for a in 0..8u128 {
            for b in 0..8u128 {
                let e = app2(sub(n), lit(n, a), lit(n, b));
                assert_eq!(normalize(&e), normalize(&lit(n, a.wrapping_sub(b) & 7)), "{a} - {b}");
            }
        }
        let (p, s) = good_sub(2);
        job.lemmas.ck("good_sub n=2", &p, &s);
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        for n in [1usize, 2, 4] {
            for (name, k, l, r) in [
                ("x - x = 0", 2, op(SUB, v(0), v(0)), Term::ZERO),
                ("x - 0 = x", 2, op(SUB, v(0), Term::ZERO), v(0)),
                ("(x + y) - y = x", 2, op(SUB, op(ADD, v(0), v(1)), v(1)), v(0)),
                ("(x - y) + y = x", 2, op(ADD, op(SUB, v(0), v(1)), v(1)), v(0)),
                ("(x - y) - z = x - (y + z)", 3, op(SUB, op(SUB, v(0), v(1)), v(2)), op(SUB, v(0), op(ADD, v(1), v(2)))),
                ("0 - x = ~(x + -1)", 2, op(SUB, Term::ZERO, v(0)), op(XOR, op(ADD, v(0), Term::ONES), Term::ONES)),
                ("~(x + y) = ~x - y", 2, op(XOR, op(ADD, v(0), v(1)), Term::ONES), op(SUB, op(XOR, v(0), Term::ONES), v(1))),
                ("(x & y) + (x | y) = x + y, bitwise nodes inside the machine", 2, op(ADD, op(AND, v(0), v(1)), op(OR, v(0), v(1))), op(ADD, v(0), v(1))),
                ("x - (y - z) = (x - y) + z", 3, op(SUB, v(0), op(SUB, v(1), v(2))), op(ADD, op(SUB, v(0), v(1)), v(2))),
            ] {
                let (p, s) = add_tree_law(job, n, k, &l, &r).unwrap_or_else(|| panic!("{name}: no encoding"));
                job.lemmas.ck(&format!("{name} at n={n}"), &p, &s);
            }
            // false laws have none
            assert!(add_tree_law(job, n, 2, &op(SUB, v(0), v(1)), &op(SUB, v(1), v(0))).is_none());
            assert!(add_tree_law(job, n, 2, &op(SUB, v(0), v(1)), &op(ADD, v(0), v(1))).is_none() || n == 1);
        }
    })
}

/// The decisions are made in plain Booleans (`Bools`); the kernel's gates (`GoodOps`, normalized) must give the same machine
/// steps, so the plain decisions match what the proofs then state.
#[test]
pub fn plain_steps_match_the_kernel_gates() {
    tatic_kernel::scoped(|| {
        let (v, op) = (|i: usize| Term::v(i), |o: usize, a: Term, b: Term| Term::op(o, a, b));
        let gops = GoodOps;
        for term in [op(ADD, op(XOR, v(0), Term::ONES), v(1)), op(SUB, v(0), op(AND, v(0), v(1))), op(LT, op(ADD, v(0), v(1)), op(OR, v(1), v(0))), op(ADD, op(ADD, v(0), v(1)), op(SUB, v(1), v(0)))] {
            let m = Machine::parse(&term).unwrap();
            let (k, c) = (2, m.carries());
            for r in 0..1usize << (k + c) {
                let bits: Vec<bool> = (0..k + c).map(|p| r >> p & 1 == 1).collect();
                let gbs: Vec<Gb> = bits.iter().map(|b| Gb { e: bit(*b), g: f() }).collect();
                let (o, next) = m.step(&Bools, &bits[..k], &bits[k..]);
                let (oe, nexte) = m.step(&gops, &gbs[..k], &gbs[k..]);
                let kernel: Vec<bool> = std::iter::once(&oe).chain(&nexte).map(|g| normalize(&g.e) == t()).collect();
                assert_eq!(std::iter::once(o).chain(next).collect::<Vec<_>>(), kernel, "{} at {bits:?}", term.show());
            }
        }
    })
}

/// A group's head is its least member by `(rank, Ord)` whatever order the pool arrives in: the pool as given,
/// reversed and rotated gives one set of conjectures, and each pairs a head below its partner (the ranks, here a term's
/// size mod 3, put the head above its partner's text in some).
#[test]
pub fn pool_conjecture_heads_are_the_least_whatever_the_pool_order() {
    use std::cmp::Ordering::Greater;
    let leaves: &[Term] = &(0..3).map(Term::v).chain([Term::ZERO, Term::ONES]).collect::<Vec<_>>();
    let pool: Vec<(usize, Term)> = (0..6)
        .flat_map(|o| leaves.iter().flat_map(move |&a| leaves.iter().map(move |&b| Term::op(o, a, b))))
        .chain(leaves.iter().copied())
        .map(|t| (t.size() % 3, t))
        .collect();
    let conj = |p: Vec<(usize, Term)>| pool_conjectures(p, 4, 3).into_iter().collect::<hashbrown::HashSet<_>>();
    let base = conj(pool.clone());
    assert!(base.len() > 100, "{} conjectures", base.len());
    let (mut reversed, mut rotated) = (pool.clone(), pool.clone());
    reversed.reverse();
    rotated.rotate_left(pool.len() / 3);
    assert!(conj(reversed) == base && conj(rotated) == base, "the conjectures depend on the pool's order");
    let rank: hashbrown::HashMap<Term, usize> = pool.iter().map(|&(r, t)| (t, r)).collect();
    for (h, t) in &base {
        assert!((rank[h], h) < (rank[t], t), "{} is not below {}", h.show(), t.show());
    }
    assert!(base.iter().any(|(h, t)| h.cmp(t) == Greater), "no rank put a head above its partner's text");
}

/// A root `lt` and a word of the same values group: the pool's key is the value class alone.
#[test]
fn a_root_lt_groups_with_a_same_valued_word() {
    let (lt, word) = (parse_term("lt(x, y)"), parse_term("and(lt(x, y), sub(0, -1))"));
    let got = pool_conjectures([(0, lt), (1, word)], 4, 3);
    assert_eq!(got.len(), 1);
    assert!(got[0] == (lt, word) || got[0] == (word, lt));
}

#[test]
pub fn lt_computes_and_its_laws_are_found_by_the_encoding_search() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let n = 4usize;
        // `lt_word` computes `a < b` as a word
        let ops = ops_for(n);
        for (a, b) in [(0u128, 0u128), (3, 5), (5, 3), (7, 7), (0, 15), (15, 0), (8, 9)] {
            let e = app2(ops[5], lit(n, a), lit(n, b));
            assert_eq!(normalize(&e), normalize(&lit(n, (a < b) as u128)), "lt {a} {b}");
        }
        let v = Term::v;
        let lt = |a: Term, b: Term| Term::op(LT, a, b);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        // an `lt`'s stream is its borrow, so below the root its parent would read the borrow as a word
        assert!(Machine::parse(&op(ADD, lt(v(0), v(1)), v(2))).is_none(), "an lt under an add");
        assert!(Machine::parse(&lt(lt(v(0), v(1)), v(2))).is_none(), "an lt under an lt");
        assert!(Machine::parse(&op(SHL1, lt(v(0), v(1)), Term::ZERO)).is_none(), "an lt under a shift");
        // lt x x = lt y y; and an operand-order law with a carry on both sides
        let laws = [
            ("lt x x = lt y y", lt(Term::v(0), Term::v(0)), lt(Term::v(1), Term::v(1))),
            ("lt (and x y) (or x y) = lt (and y x) (or y x)", lt(op(AND, v(0), v(1)), op(OR, v(0), v(1))), lt(op(AND, v(1), v(0)), op(OR, v(1), v(0)))),
        ];
        for (name, t1, t2) in &laws {
            let (p, s) = add_tree_law(job, n, 2, t1, t2).unwrap_or_else(|| panic!("no proof: {name}"));
            job.lemmas.ck(name, &p, &s);
        }
        // laws whose carries have unreachable states (the borrow of `x - 0` never becomes 1, the borrow of `x + y < x` equals
        // the add's carry): the encoding over all states already finds them, since the start states' classes ignore those states
        for (name, t1, t2) in [
            ("lt x 0 = lt y 0", lt(Term::v(0), Term::ZERO), lt(Term::v(1), Term::ZERO)),
            ("lt (x+y) x = lt (x+y) y", lt(op(ADD, v(0), v(1)), Term::v(0)), lt(op(ADD, v(0), v(1)), Term::v(1))),
        ] {
            let (p, s) = add_tree_law(job, n, 2, &t1, &t2).unwrap_or_else(|| panic!("no proof: {name}"));
            job.lemmas.ck(name, &p, &s);
        }
        // false laws are not proved: by the plausibility screen, and a wrong proof would not check
        assert!(add_tree_law(job, n, 2, &lt(Term::v(0), Term::v(1)), &lt(Term::v(1), Term::v(0))).is_none());
        assert!(add_tree_law(job, n, 2, &lt(Term::v(0), Term::v(1)), &lt(Term::v(0), op(ADD, v(1), Term::ONES))).is_none());
    })
}

/// `x << k` or `x >> k` as `k` one-bit shifts.
#[cfg(test)]
pub fn shift_k(k: usize, left: bool, a: Term) -> Term {
    (0..k).fold(a, |acc, _| Term::op(if left { 6 } else { 7 }, acc, Term::ZERO))
}

#[test]
pub fn shift_ops_compute_and_shift_laws_check_and_false_ones_fail() {
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let sh = shift_k;
        let bw = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        for n in [1usize, 2, 4] {
            // the Church shifts compute
            for x in 0..1u128 << n {
                for (k, left) in [(0usize, true), (1, true), (2, false), (3, true)] {
                    let want = if left { (x << k) & ((1 << n) - 1) } else { x >> k };
                    assert_eq!(normalize(&app(shift_bv(n, k, left), lit(n, x))), normalize(&lit(n, want)), "n={n} x={x} k={k} left={left}");
                }
            }
            let laws = [
                ("shl1 (and x y) = and (shl1 x) (shl1 y)", sh(1, true, bw(1, v(0), v(1))), bw(1, sh(1, true, v(0)), sh(1, true, v(1)))),
                ("shr1 (or x y) = or (shr1 x) (shr1 y)", sh(1, false, bw(2, v(0), v(1))), bw(2, sh(1, false, v(0)), sh(1, false, v(1)))),
                ("shr1 (shl1 x) = and x (shr1 (shl1 -1))", sh(1, false, sh(1, true, v(0))), bw(1, v(0), sh(1, false, sh(1, true, Term::ONES)))),
                ("xor (shl1 x) (shl1 x) = 0", bw(3, sh(1, true, v(0)), sh(1, true, v(0))), Term::ZERO),
                ("shl0 x = x", sh(0, true, v(0)), v(0)),
                ("shl n x = 0", sh(n, true, v(0)), Term::ZERO),
                ("shr n x = 0", sh(n, false, v(0)), Term::ZERO),
            ];
            for (name, t1, t2) in &laws {
                let (p, s) = bitwise_law_k(n, 2, t1, t2);
                ck(&format!("{name}, n={n}"), &p, &s);
            }
            // false laws do not check (skipped when the two sides happen to agree at this width)
            for (t1, t2) in [(sh(1, true, v(0)), v(0)), (sh(1, true, v(0)), sh(1, false, v(0))), (sh(1, false, sh(1, true, v(0))), v(0))] {
                if (0..1u128 << n).all(|x| t1.interp(n, &[x, 0]) == t2.interp(n, &[x, 0])) {
                    continue;
                }
                let (p, s) = bitwise_law_k(n, 2, &t1, &t2);
                assert!(holds(&p, &s).is_err(), "false law checked: {} = {}, n={n}", t1.show(), t2.show());
            }
        }
    })
}

#[test]
pub fn large_sums_with_shared_subterms_stay_provable() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let add = |a: Term, b: Term| Term::op(ADD, a, b);
        let s = add(add(v(0), v(1)), v(2)); // two carries
        // 8 carries on each side, within `TREE_BITS` (a step generalizing S to a variable was removed as redundant)
        let t1 = add(s, add(s, s));
        let t2 = add(add(s, s), s);
        let (p, st) = rewrite_law(job, 2, 3, &t1, &t2).expect("proved");
        job.lemmas.ck("add S (add S S) = add (add S S) S", &p, &st);
        // not equal: no proof
        assert!(rewrite_law(job, 2, 3, &t1, &add(add(s, s), v(0))).is_none());
    })
}

// ---- Left shifts inside machines (search note section 21): `shl1 a` is a delay cell, a carry whose next value is
// the operand's bit and whose output is the previous one, so sums with shifts are ordinary machines.

#[test]
pub fn shifts_inside_sums_are_machines_and_their_laws_check() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let shl = |a: Term| op(SHL1, a, Term::ZERO);
        let n = 4usize;
        let laws = [
            ("shl1 x = add x x", shl(v(0)), op(ADD, v(0), v(0))),
            ("shl1 (add x y) = add (shl1 x) (shl1 y)", shl(op(ADD, v(0), v(1))), op(ADD, shl(v(0)), shl(v(1)))),
            ("shl1 (sub x y) = sub (shl1 x) (shl1 y)", shl(op(SUB, v(0), v(1))), op(SUB, shl(v(0)), shl(v(1)))),
            ("shl1 (shl1 x) = add (add x x) (add x x)", shl(shl(v(0))), op(ADD, op(ADD, v(0), v(0)), op(ADD, v(0), v(0)))),
            ("add x (shl1 x) = add (shl1 x) x", op(ADD, v(0), shl(v(0))), op(ADD, shl(v(0)), v(0))),
            ("add (shl1 x) y = add y (shl1 x)", op(ADD, shl(v(0)), v(1)), op(ADD, v(1), shl(v(0)))),
            ("shl1 (xor x y) = xor (shl1 x) (shl1 y)", shl(op(XOR, v(0), v(1))), op(XOR, shl(v(0)), shl(v(1)))),
        ];
        for (name, t1, t2) in &laws {
            let (p, s) = add_tree_law(job, n, 2, t1, t2).unwrap_or_else(|| panic!("no proof: {name}"));
            job.lemmas.ck(name, &p, &s);
        }
        // false laws get no proof
        assert!(add_tree_law(job, n, 2, &shl(v(0)), &v(0)).is_none());
        assert!(add_tree_law(job, n, 2, &shl(v(0)), &op(ADD, v(0), v(1))).is_none());
    })
}

/// `c * t` (mod 2^n) as shift-and-add: the sum of `shl1^i t` over the set bits `i` of `c`.
#[cfg(test)]
pub fn mul_const(c: u32, t: &Term) -> Term {
    let shl = |a: Term, k: u32| (0..k).fold(a, |acc, _| Term::op(SHL1, acc, Term::ZERO));
    let mut parts = (0..32).filter(|i| c >> i & 1 == 1).map(|i| shl(*t, i));
    let first = parts.next().expect("c is nonzero");
    parts.fold(first, |acc, p| Term::op(ADD, acc, p))
}

#[test]
pub fn multiplication_by_constants_as_shift_and_add_machines() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = |i: usize| Term::v(i);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let shl = |a: Term| op(SHL1, a, Term::ZERO);
        let n = 4usize;
        let laws = [
            ("3x = x + 2x, written both ways", mul_const(3, &v(0)), op(ADD, shl(v(0)), v(0))),
            ("2x = x + x", mul_const(2, &v(0)), op(ADD, v(0), v(0))),
            ("6x = 2 * 3x", mul_const(6, &v(0)), shl(mul_const(3, &v(0)))),
            ("5x = 4x + x", mul_const(5, &v(0)), op(ADD, v(0), shl(shl(v(0))))),
            ("7x = 8x - x", mul_const(7, &v(0)), op(SUB, shl(shl(shl(v(0)))), v(0))),
            ("3 (x + y) = 3x + 3y", mul_const(3, &op(ADD, v(0), v(1))), op(ADD, mul_const(3, &v(0)), mul_const(3, &v(1)))),
            ("3 (x - y) = 3x - 3y", mul_const(3, &op(SUB, v(0), v(1))), op(SUB, mul_const(3, &v(0)), mul_const(3, &v(1)))),
            ("(x + y) + 2 (x + y) = 3x + 3y", op(ADD, op(ADD, v(0), v(1)), shl(op(ADD, v(0), v(1)))), op(ADD, mul_const(3, &v(0)), mul_const(3, &v(1)))),
        ];
        for (name, t1, t2) in &laws {
            assert!(t1.is_law(t2, 2), "{name} is not a law");
            let t0 = Instant::now();
            let (p, s) = add_tree_law(job, n, 2, t1, t2).unwrap_or_else(|| panic!("no proof: {name}"));
            let built = t0.elapsed();
            job.lemmas.ck(name, &p, &s);
            println!("MUL {name}: build {built:?}, total {:?}", t0.elapsed());
        }
        // false: 3x is not 4x - 2
        assert!(add_tree_law(job, n, 2, &mul_const(3, &v(0)), &mul_const(5, &v(0))).is_none());
    })
}
