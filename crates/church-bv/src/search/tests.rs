use super::*;

/// `shuffled`: the given laws in an order fixed per salt whatever order they come in, different between salts; salt 0 is
/// the text order.
#[test]
pub fn shuffle_is_a_fixed_permutation() {
    let laws: Vec<(Term, Term)> = (0..50).map(|i| (Term::v(0), (0..i).fold(Term::v(1), |t, _| Term::op(ADD, t, Term::v(2))))).collect();
    let (text, a, a2, b) = (shuffled(laws.clone(), 0), shuffled(laws.clone(), 1), shuffled(laws.clone(), 1), shuffled(laws.clone(), 2));
    let mut by_text = laws.clone();
    by_text.sort_by_cached_key(|(x, y)| (x.show(), y.show()));
    assert!(text == by_text, "salt 0 is the text order");
    assert!(a == a2, "same salt, same order");
    assert!(a != text && a != b);
    let set = |v: &Vec<(Term, Term)>| v.iter().cloned().collect::<hashbrown::HashSet<_>>();
    assert!(set(&a) == set(&text) && set(&b) == set(&text) && a.len() == text.len(), "a permutation");
    let reversed: Vec<(Term, Term)> = laws.iter().rev().cloned().collect();
    for salt in [0, 1, 2] {
        assert!(shuffled(reversed.clone(), salt) == shuffled(laws.clone(), salt), "salt {salt}: the order given matters");
    }
}

/// `Fnv` is FNV-1a 64 of the text written into it, and `shuffled`'s order is that hash's of each law's text
/// `{salt}|{lhs} = {rhs}` (none at salt 0), then the text: the order the pinned sequences were built in, when the text was
/// built first. Over laws whose
/// sides are every term to size 3 (all operators, variables and constants).
#[test]
pub fn shuffled_orders_by_the_fnv_of_the_law_text() {
    use std::fmt::Write;
    let fnv1a = |s: &str| s.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, c| (h ^ c as u64).wrapping_mul(0x100_0000_01b3));
    assert_eq!(Fnv::of(|h| h.write_str("a")), 0xaf63_dc4c_8601_ec8c, "FNV-1a 64 of \"a\"");
    assert_eq!(Fnv::of(|h| h.write_str("ab").and_then(|()| h.write_str("c"))), fnv1a("abc"), "pieces hash as the whole");
    let leaves: &[Term] = &(0..VARS.len()).map(Term::v).chain([Term::ZERO, Term::ONES]).collect::<Vec<_>>();
    let to3: Vec<Term> = (0..OP_INFO.len())
        .flat_map(|o| leaves.iter().flat_map(move |&x| leaves.iter().map(move |&y| Term::op(o, x, y))))
        .chain(leaves.iter().copied())
        .collect();
    let laws: Vec<(Term, Term)> = to3.iter().copied().zip(to3.iter().rev().copied()).collect();
    for salt in [0, 1, 2, 7] {
        let mut by_text = laws.clone();
        by_text.sort_by_cached_key(|(a, b)| (if salt == 0 { 0 } else { fnv1a(&format!("{salt}|{} = {}", a.show(), b.show())) }, a.show(), b.show()));
        assert!(shuffled(laws.clone(), salt) == by_text, "salt {salt}");
    }
}

#[test]
#[should_panic(expected = "RULEMINER_LAWS=25O")]
fn num_stops_at_an_unparsable_value() {
    num(&|_| Some("25O".to_string()), "RULEMINER_LAWS", 250);
}

/// Laws written as a law file (`driver::extras::write_laws`) and read back (`read_named_laws`) are the same laws, names included:
/// the equal pairs of the binary operators over `leaves3`, at width 4.
#[test]
pub fn laws_survive_a_law_file() {
    let leaves = &leaves3();
    let pool: Vec<Term> = (0..6).flat_map(|o| leaves.iter().flat_map(move |&a| leaves.iter().map(move |&b| Term::op(o, a, b)))).collect();
    // the conjectures in text order, sampled by stride down to about 60
    let conj = shuffled(pool_conjectures(pool.into_iter().map(|t| (0, t)), 4, STREAM_VARS), 0);
    let stride = (conj.len() / 60).max(1);
    let laws: Vec<(String, Term, Term)> = conj.into_iter().step_by(stride).take(60).map(|(a, b)| (format!("{} = {}", a.show(), b.show()), a, b)).collect();
    assert!(laws.len() >= 20, "{} laws", laws.len());
    let path = std::env::temp_dir().join(format!("law_file_{}.txt", std::process::id()));
    std::fs::write(&path, laws_text(&laws)).unwrap();
    let back = read_named_laws(path.to_str().unwrap());
    std::fs::remove_file(&path).unwrap();
    assert!(back == laws);
}

#[test]
pub fn guard_plan_samples_and_weights() {
    assert_eq!(guard_plan(538, 120), (5, 4981)); // 108 laws sampled, each standing for about 5
    assert_eq!(guard_plan(100, 1000), (1, 1000)); // k above the count: every law, unit weight
    assert_eq!(guard_plan(100, 100), (1, 1000));
    let (step, w) = guard_plan(7, 3);
    assert_eq!((step, w), (3, 2333)); // laws 0, 3, 6: three laws for seven
    assert_eq!(guard_plan(0, 5).0, 1); // no clean laws: nothing to sample (the caller skips the guard)
}

/// Rule miner (search note section 36; parts in `miner.rs` and `miner/`, switches in `MinerConfig`): rewrite rules for the laws of
/// `RULEMINER_LAWFILE` that still need a whole-term machine proof under the rules in force (the "stragglers"); a
/// candidate is tried on the stragglers whose normalized terms contain an instance of its left side and scores by the
/// machine proofs it removes.
pub(super) fn rule_miner() {
    crate::miner::run(&Setup::process())
}

/// `bitwise_law_k` dispatches to the per-position prover when a shift occurs: shl1 distributes over the bitwise
/// operators, and a false shift law fails to check.
#[test]
pub fn bitwise_law_proves_shift_laws_and_rejects_false_ones() {
    tatic_kernel::scoped(|| {
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let shl = |a: Term| op(SHL1, a, Term::ZERO);
        let (x, y) = (Term::v(0), Term::v(1));
        for n in [3, 4] {
            for o in 1..=3 {
                let (p, s) = bitwise_law_k(n, 2, &shl(op(o, x, y)), &op(o, shl(x), shl(y)));
                ck("shl over bitwise", &p, &s);
            }
            let (p, s) = bitwise_law_k(n, 2, &shl(x), &x);
            assert!(holds(&p, &s).is_err(), "shl x = x must fail");
        }
    })
}

/// A not has one spelling, the class table's `xor(t, -1)`: the built-in `subnot` (`sub(-1, x) -> xor(x, -1)`) is provable,
/// and both spellings rewrite to `xor(x, -1)` (docs/tier-cycle/, "Two spellings of not are the seam").
#[test]
pub fn subnot_rule_is_provable_and_nots_have_one_spelling() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (l, r) = (parse_term("sub(-1, x)"), parse_term("xor(x, -1)"));
        let rule = job.setup().fixed_rules().iter().find(|x| x.name == "subnot").map(|x| (x.lhs.show(), x.rhs.show()));
        assert_eq!(rule, Some((l.show(), r.show())), "the built-in subnot is sub(-1, x) -> xor(x, -1)");
        for n in [3, 4] {
            let (p, s) = prove_rule(job, n, 1, &l, &r).expect("sub(-1, x) = xor(x, -1)");
            job.lemmas.ck("subnot", &p, &s);
            for t in [&l, &r] {
                let nf = job.measured(LAW_STEPS, |job| rewrite(job, t, n, 1).0).0;
                assert_eq!(nf.show(), r.show(), "{} rewrites to the not's one spelling", t.show());
            }
        }
    })
}

/// `rewrite_law` closes `lt` laws: operands rewritten under the root, then congruence; a false law is refused.
#[test]
pub fn rewrite_law_proves_lt_laws() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (x, y) = (Term::v(0), Term::v(1));
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let n = 4;
        for (name, t1, t2) in [
            ("lt (x + 0) y = lt x y", op(LT, op(ADD, x, Term::ZERO), y), op(LT, x, y)),
            ("lt (x + y) y = lt (y + x) y", op(LT, op(ADD, x, y), y), op(LT, op(ADD, y, x), y)),
            ("lt (x + y) (x + x) = lt (y + x) (x + x)", op(LT, op(ADD, x, y), op(ADD, x, x)), op(LT, op(ADD, y, x), op(ADD, x, x))),
        ] {
            let (p, s) = rewrite_law(job, n, 2, &t1, &t2).unwrap_or_else(|| panic!("{name}: no proof"));
            job.lemmas.ck(name, &p, &s);
        }
        assert!(rewrite_law(job, n, 2, &op(LT, x, y), &op(LT, y, x)).is_none());
    })
}

#[test]
pub fn lt_rules_with_constant_right_sides_are_provable() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let lt = |a: Term, b: Term| Term::op(LT, a, b);
        let n = 4;
        for k in [1usize, 2] {
            for (l, r) in [(lt(Term::ONES, Term::v(0)), lt(Term::ONES, Term::ONES)), (lt(Term::v(0), Term::v(0)), lt(Term::ONES, Term::ONES))] {
                let (p, s) = prove_rule(job, n, k, &l, &r).unwrap_or_else(|| panic!("k={k}: {} -> {}", l.show(), r.show()));
                job.lemmas.ck("lt rule", &p, &s);
            }
        }
    })
}

/// Two root rules close `lt(x, x) = lt(-1, x + y)` without a machine proof of the whole law.
#[test]
pub fn lt_root_rules_close_constant_false_laws() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (x, y) = (Term::v(0), Term::v(1));
        let lt = |a: Term, b: Term| Term::op(LT, a, b);
        let add = |a: Term, b: Term| Term::op(ADD, a, b);
        let falsum = lt(Term::ONES, Term::ONES);
        let (r, spent) = job.spent(|job| job.with_mined(vec![(lt(x, x), falsum), (lt(Term::ONES, x), falsum)], |job| rewrite_law(job, 4, 2, &lt(x, x), &lt(Term::ONES, add(x, y)))));
        let fell = spent.fallbacks;
        let (p, s) = r.expect("proved");
        job.lemmas.ck("lt(x,x) = lt(-1, x+y)", &p, &s);
        assert_eq!(fell, 0, "no whole-term machine proof");
    })
}

#[test]
pub fn shr_mask_proves_root_shift_laws_over_arithmetic_and_rejects_false_ones() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = Term::v;
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let shr = |a: Term| op(SHR1, a, Term::ZERO);
        let laws = [
            // closed argument: shr1 1 = 0
            (Term::ZERO, shr(op(SUB, Term::ZERO, Term::ONES))),
            // the arguments differ only in bit 0
            (shr(op(ADD, v(0), v(0))), shr(op(SUB, op(ADD, v(0), v(0)), Term::ONES))),
            (shr(op(ADD, op(SUB, v(0), Term::ONES), v(1))), shr(op(SUB, op(ADD, v(0), v(1)), Term::ONES))),
            // shifts the rewriter pushes down to atoms (`shr1 (1)`, `shr1 -1`): closed by the mask on the original sides
            (Term::ZERO, shr(op(AND, op(SUB, Term::ZERO, Term::ONES), v(1)))),
            (shr(op(AND, op(XOR, v(0), v(1)), v(0))), shr(op(AND, v(0), op(XOR, v(1), Term::ONES)))),
        ];
        for n in [1usize, 3, 4] {
            for (l, r) in &laws {
                let (p, s) = rewrite_law(job, n, 2, l, r).unwrap_or_else(|| panic!("no proof: {} = {} at n={n}", l.show(), r.show()));
                job.lemmas.ck(&format!("{} = {} at n={n}", l.show(), r.show()), &p, &s);
            }
        }
        // not laws: the arguments differ above bit 0
        for (l, r) in [(shr(op(ADD, v(0), v(1))), shr(op(ADD, v(0), v(0)))), (Term::ZERO, shr(op(ADD, v(0), Term::ONES)))] {
            assert!(rewrite_law(job, 4, 2, &l, &r).is_none(), "{} = {}", l.show(), r.show());
        }
    })
}

/// Lemma ablation, end to end (search note section 51): the library lemmas `add x 0 = x`, `add 0 x = x`, `add x y = add y x`,
/// `add x ~x = -1` and associativity are proved from the statement alone, by the Moore-refinement encoding search inside
/// `add_tree_law` (no rewrite rule, no hand-written invariant), and checked by the kernel at several widths.
#[test]
pub fn encoding_search_rediscovers_library_lemmas_from_statements() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let v = Term::v;
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let laws = [
            ("add x 0 = x", 1, op(ADD, v(0), Term::ZERO), v(0)),
            ("add 0 x = x", 1, op(ADD, Term::ZERO, v(0)), v(0)),
            ("add x y = add y x", 2, op(ADD, v(0), v(1)), op(ADD, v(1), v(0))),
            ("add x ~x = -1", 1, op(ADD, v(0), op(XOR, v(0), Term::ONES)), Term::ONES),
            ("add (add x y) z = add x (add y z)", 3, op(ADD, op(ADD, v(0), v(1)), v(2)), op(ADD, v(0), op(ADD, v(1), v(2)))),
        ];
        for n in [1usize, 3, 4] {
            for (name, k, l, r) in &laws {
                let (p, s) = add_tree_law(job, n, *k, l, r).unwrap_or_else(|| panic!("no proof: {name} at n={n}"));
                job.lemmas.ck(&format!("{name} at n={n}"), &p, &s);
            }
        }
        // a non-law is refused
        assert!(add_tree_law(job, 4, 2, &op(ADD, v(0), v(1)), &op(ADD, v(0), v(0))).is_none());
    })
}

// ---- Variable multiplication as a circuit (search note section 58, goal D option b): `mul x y` as shift-and-add
// partial products over bits, `row_i[j] = y_i & x_(j-i)`, summed by ripple adders. Laws are proved per width by case
// analysis on all 2n input bits with `refl` leaves, so they are finite and compare circuits only (no numeric meaning).

#[cfg(test)]
pub type KBitsFn<'a> = &'a dyn Fn(&[Vec<Expr>]) -> Vec<Expr>;

/// `Pi x y. GoodBv x -> GoodBv y -> Id(Bv_n, L x y, R x y)` where `L`, `R` are the circuits of the output-bit
/// functions `l`, `r` of the `n` bits of `x` and of `y`. Per output bit, case analysis on all `2n` input bits with
/// `refl` leaves, then `cong_n` and the witness eliminations (the skeleton of `bitwise_law_k`).
#[cfg(test)]
pub fn circuit_law(n: usize, l: BitsFn, r: BitsFn) -> (Expr, Expr) {
    let (lc, rc) = (bits_circuit(n, l), bits_circuit(n, r));
    circuit_law_k(n, 2, &|a| (app2(lc, a[0], a[1]), app2(rc, a[0], a[1])), &|v| l(&v[0], &v[1]), &|v| r(&v[0], &v[1]))
}

/// As `circuit_law` over `k` vectors: `sides(vectors)` builds the two sides from circuits, `l`/`r` give their output
/// bits from the `k` vectors' bits (the sides must reduce to those bits by conversion).
#[cfg(test)]
pub fn circuit_law_k(n: usize, k: usize, sides: &dyn Fn(&[Expr]) -> (Expr, Expr), l: KBitsFn, r: KBitsFn) -> (Expr, Expr) {
    let split = |v: &[Expr]| -> Vec<Vec<Expr>> { (0..k).map(|i| v[i * n..(i + 1) * n].to_vec()).collect() };
    let lemmas: Vec<Expr> = (0..n)
        .map(|j| {
            lemma_n(
                k * n,
                &|v| id(bool0(), l(&split(v))[j], r(&split(v))[j]),
                &|b| refl(l(&split(&b.iter().map(|x| bit(*x)).collect::<Vec<_>>()))[j]),
            )
            .0
        })
        .collect();
    k_var_law_to(n, k, sides, &|bits, goods| {
        let vb: Vec<Vec<Expr>> = (0..k).map(|v| (0..n).map(|i| bits(v, i)).collect()).collect();
        let (s1, s2) = (l(&vb), r(&vb));
        let witnesses: Vec<Expr> = (0..k).flat_map(|v| (0..n).map(move |i| (v, i))).map(|(v, i)| goods(v, i)).collect();
        let e = (0..n).map(|j| apps(lemmas[j], vb.iter().flatten().cloned().chain(witnesses.iter().cloned()).collect())).collect();
        let fbody = bits_to_bv(n);
        cong_n(&bool0(), &bv_ty(n), &fbody, &s1, &s2, e)
    })
}

#[cfg(test)]
pub fn const_bits(n: usize, c: u128) -> Vec<Expr> {
    (0..n).map(|i| bit((c >> i) & 1 == 1)).collect()
}

#[test]
pub fn mul_circuit_laws_by_case_analysis_and_false_ones_rejected() {
    for n in [2usize, 3, 4] {
        tatic_kernel::scoped(|| {
            let m = |x: &[Expr], y: &[Expr]| mul_bits(n, x, y);
            let t0 = Instant::now();
            let laws: Vec<(&str, Box<BitsDyn>, Box<BitsDyn>)> = vec![
                ("mul x y = mul y x", Box::new(move |x, y| mul_bits(n, x, y)), Box::new(move |x, y| mul_bits(n, y, x))),
                ("mul x 1 = x", Box::new(move |x, _| mul_bits(n, x, &const_bits(n, 1))), Box::new(|x, _| x.to_vec())),
                ("mul x 0 = 0", Box::new(move |x, _| mul_bits(n, x, &const_bits(n, 0))), Box::new(move |_, _| const_bits(n, 0))),
                ("mul x 2 = add x x", Box::new(move |x, _| mul_bits(n, x, &const_bits(n, 2))), Box::new(|x, _| add_rows(x, x))),
            ];
            for (name, l, r) in &laws {
                let (p, s) = circuit_law(n, &**l, &**r);
                ck(&format!("{name} n={n}"), &p, &s);
                println!("MUL {name} n={n}: {:?}", t0.elapsed());
            }
            let (p, s) = circuit_law(n, &m, &|x, y| add_rows(x, y));
            assert!(holds(&p, &s).is_err(), "mul = add must be rejected, n={n}");
        })
    }
}

/// Three-vector laws: `mul` distributes over `add`, and is associative (circuits composed from the two-vector ones).
#[test]
pub fn mul_circuit_three_vector_laws() {
    for n in [2usize, 3] {
        tatic_kernel::scoped(|| {
            let (mc, ac) = (bits_circuit(n, &move |x, y| mul_bits(n, x, y)), bits_circuit(n, &|x, y| add_rows(x, y)));
            let t0 = Instant::now();
            let dist = circuit_law_k(
                n,
                3,
                &|a| (app2(mc, a[0], app2(ac, a[1], a[2])), app2(ac, app2(mc, a[0], a[1]), app2(mc, a[0], a[2]))),
                &|v| mul_bits(n, &v[0], &add_rows(&v[1], &v[2])),
                &|v| add_rows(&mul_bits(n, &v[0], &v[1]), &mul_bits(n, &v[0], &v[2])),
            );
            ck(&format!("mul distributes n={n}"), &dist.0, &dist.1);
            let assoc = circuit_law_k(
                n,
                3,
                &|a| (app2(mc, app2(mc, a[0], a[1]), a[2]), app2(mc, a[0], app2(mc, a[1], a[2]))),
                &|v| mul_bits(n, &mul_bits(n, &v[0], &v[1]), &v[2]),
                &|v| mul_bits(n, &v[0], &mul_bits(n, &v[1], &v[2])),
            );
            ck(&format!("mul assoc n={n}"), &assoc.0, &assoc.1);
            println!("MUL3 n={n}: {:?}", t0.elapsed());
            // false: x * (y + z) = x * y + z
            let bad = circuit_law_k(
                n,
                3,
                &|a| (app2(mc, a[0], app2(ac, a[1], a[2])), app2(ac, app2(mc, a[0], a[1]), a[2])),
                &|v| mul_bits(n, &v[0], &add_rows(&v[1], &v[2])),
                &|v| add_rows(&mul_bits(n, &v[0], &v[1]), &v[2]),
            );
            assert!(holds(&bad.0, &bad.1).is_err(), "false distributivity must be rejected, n={n}");
        })
    }
}

/// Whether `l -> r` decreases in the rule order and is provable at widths 3 and 4 (the admission test for a rule).
#[cfg(test)]
pub fn rule_admissible(job: &mut Job, l: &Term, r: &Term) -> bool {
    rule_order_ok(l, r) && [3usize, 4].iter().all(|&n| prove_rule(job, n, l.max_var().max(r.max_var()) + 1, l, r).is_some())
}

#[test]
pub fn promoted_rules_are_ordered_and_provable() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        for (l, r) in promoted_rules() {
            assert_eq!(parse_term(&l.show()).show(), l.show());
            assert!(rule_admissible(job, l, r), "{} -> {} is not decreasing in the rule order or not provable at widths 3 and 4", l.show(), r.show());
        }
    })
}

/// The admission test refuses wrong rules: every promoted rule with its right side replaced by another promoted rule's
/// right side over the same variables (so it stays well-formed and, where the order allows, decreasing) is refused unless
/// it happens to be a true law.
#[test]
pub fn rule_admission_refuses_wrong_rules() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let rs = promoted_rules();
        let (mut refused, mut tried) = (0, 0);
        for (l, _) in rs {
            for (_, r) in rs {
                let vars = |t: &Term| (0..8).filter(|v| t.has_var(*v)).collect::<Vec<_>>();
                if vars(r).iter().any(|v| !vars(l).contains(v)) || l.size() <= r.size() {
                    continue;
                }
                tried += 1;
                let true_law = l.is_law(r, 2);
                if !true_law {
                    assert!(!rule_admissible(job, l, r), "wrong rule admitted: {} -> {}", l.show(), r.show());
                    refused += 1;
                }
            }
        }
        println!("ADMISSION {refused} wrong rules refused of {tried} tried");
        assert!(refused > 50, "too few wrong rules exercised: {refused}");
    })
}

/// `Term`'s `Ord` is the order of the `show()` text: on every pair of terms to size 3 over all operators, variables and
/// constants, and on every term to size 5 and every class-table representative, where a sort by it is the text sort
/// and each term compares below the next in text order. A variable past `VARS` has no text; it sorts after `z`, by index.
#[test]
pub fn term_order_is_the_text_order() {
    use std::cmp::Ordering::{Greater, Less};
    let leaves: Vec<Term> = (0..VARS.len()).map(Term::v).chain([Term::ZERO, Term::ONES]).collect();
    let ops = |xs: &[Term], ys: &[Term]| -> Vec<Term> {
        (0..OP_INFO.len()).flat_map(|o| xs.iter().flat_map(move |&x| ys.iter().map(move |&y| Term::op(o, x, y)))).collect()
    };
    let size3 = ops(&leaves, &leaves);
    let to3: Vec<Term> = leaves.iter().chain(&size3).copied().collect();
    for a in &to3 {
        for b in &to3 {
            assert_eq!(a.cmp(b), a.show().cmp(&b.show()), "{} vs {}", a.show(), b.show());
        }
    }
    let past = [Term::v(VARS.len()), Term::v(VARS.len() + 1), Term::v(40)];
    assert!(past.windows(2).all(|w| w[0] < w[1]), "past VARS, by index");
    assert!(past.iter().all(|&p| to3.iter().all(|&t| t < p)), "past VARS, after every term to size 3 with a text (z the last)");
    let to5: Vec<Term> = to3.iter().copied().chain(ops(&size3, &leaves)).chain(ops(&leaves, &size3)).collect();
    for mut ts in [to5, crate::classes::Classes::get().reps().collect()] {
        let mut by_text = ts.clone();
        by_text.sort_by_cached_key(|t| t.show());
        for w in by_text.windows(2) {
            assert_eq!((w[0].cmp(&w[1]), w[1].cmp(&w[0])), (Less, Greater), "{} vs {}", w[0].show(), w[1].show());
        }
        ts.sort_unstable();
        assert!(ts == by_text, "the sort by Ord is not the text sort");
    }
}

/// The twin key is the same for two laws that differ by renaming variables, is `None` for a law whose sides are equal
/// below their roots, keeps each side's root (both sides of `sub(y, y) = and(x, 0)` are `0`), and leaves a law between
/// two members of one class (associativity) nontrivial.
#[test]
pub fn twin_keys_rename_normalize_below_roots_and_keep_them() {
    let p = parse_term;
    let swap = twin_key(&p("sub(or(y, x), y)"), &p("and(y, z)"));
    assert!(twin_key(&p("sub(or(x, y), x)"), &p("and(x, z)")) == swap, "renaming x and y");
    assert!(swap.is_some());
    assert!(twin_key(&p("add(sub(y, y), x)"), &p("add(0, x)")).is_none(), "sides equal below their roots");
    assert!(twin_key(&p("sub(y, y)"), &p("and(x, 0)")).is_some(), "a side's root stays");
    assert!(twin_key(&p("add(add(x, y), z)"), &p("add(x, add(y, z))")).is_some(), "a law within one class");
    assert!(twin_key(&p("and(or(x, sub(y, 0)), z)"), &p("z")) == twin_key(&p("and(or(x, y), z)"), &p("z")), "padding below the root");
}

/// The key sorts the children of every commutative node, so laws that differ by commuting under an `lt` (which the
/// class table's representatives never hold) share a key; a law whose sides differ only by commutation below the root
/// is trivial, a swap at the root is a law, and a non-commutative operator's operands stay in place.
#[test]
pub fn twin_keys_sort_commutative_nodes_at_every_depth() {
    let p = parse_term;
    let k = |a: &str, b: &str| twin_key(&p(a), &p(b));
    assert!(
        k("lt(z, x)", "lt(add(lt(z, x), -1), add(y, add(y, -1)))") == k("lt(x, z)", "lt(add(-1, lt(x, z)), add(y, add(y, -1)))"),
        "held_lt laws that differ by a commuted add under an lt"
    );
    assert!(
        k("and(y, and(add(x, add(y, z)), add(y, and(x, z))))", "and(y, and(add(y, and(z, x)), add(y, add(x, z))))").is_none(),
        "sides equal after commuting below the root"
    );
    assert!(k("and(add(x, y), or(y, z))", "and(or(y, z), add(x, y))").is_some(), "a swap at the root is a law");
    assert!(k("and(add(x, y), or(y, z))", "x") == k("and(or(y, z), add(x, y))", "x"), "the key sorts the root's children too");
    assert!(k("and(sub(x, y), z)", "or(x, z)") != k("and(sub(y, x), z)", "or(x, z)"), "sub is not commutative");
}

#[test]
pub fn tie_break_orients_reassociation_and_leaves_commutativity_permutative() {
    let t = |s: &str| parse_term(s);
    for (l, r) in [("sub(sub(x, y), z)", "sub(x, add(y, z))"), ("add(sub(x, y), z)", "sub(add(x, z), y)")] {
        let (l, r) = (t(l), t(r));
        assert!(!rule_order_ok(&l, &r) && rule_order_or_tie(&l, &r), "{} -> {}", l.show(), r.show());
        assert!(!rule_order_or_tie(&r, &l), "{} -> {} must not be oriented both ways", r.show(), l.show());
    }
    let (l, r) = (t("add(x, y)"), t("add(y, x)"));
    // commutativity is not oriented by the tie-break; it is permutative (instance-ordered), in both directions
    assert!(!tie_greater(&l, &r) && !tie_greater(&r, &l) && rule_permutative(&l, &r) && rule_permutative(&r, &l));
}

#[test]
pub fn permutative_rules_are_admitted_and_oriented_by_instance() {
    let t = |s: &str| parse_term(s);
    let (l, r) = (t("add(sub(x, y), z)"), t("add(sub(z, y), x)"));
    assert!(rule_permutative(&l, &r) && rule_order_or_tie(&l, &r));
    assert!(!rule_permutative(&t("sub(sub(x, y), z)"), &t("sub(x, add(y, z))")), "reassociation is oriented by the tie-break instead");
}

/// Debug aid: the normal forms of both sides of the laws in `NF_LAWS` (`lhs = rhs` per line) under the built-in rules plus
/// the `lhs -> rhs` rules in `NF_RULES`, three variables, width 4.
#[test]
#[ignore]
pub fn normal_forms() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let rules: Vec<(Term, Term)> = parse_rules(&std::fs::read_to_string(job.setup().var("NF_RULES").unwrap_or_default()).unwrap_or_default());
        let rules = job.rules().with_mined(job.setup(), rules).tracing(job.setup().flag("NF_TRACE", false));
        job.with_rules(rules, |job| {
            let (n, k) = (4, 3);
            for line in std::fs::read_to_string(job.setup().var("NF_LAWS").unwrap()).unwrap().lines().filter(|l| l.contains(" = ")) {
                let (a, b) = line.split_once(" = ").unwrap();
                let (a, b) = (parse_term(a), parse_term(b));
                // each side with its own budget, as in `rewrite_law`; `steps` is what each used (200 or more: it used the budget up)
                let mut side = |t: &Term| {
                    let (nf, spent) = job.measured(LAW_STEPS, |job| rewrite(job, t, n, k).0);
                    (nf, spent.steps)
                };
                let ((na, sa), (nb, sb)) = (side(&a), side(&b));
                let carries = |t: &Term| Machine::parse(t).map_or(0, |m| m.carries());
                println!("NF {} | {} {} carries {}/{} steps {sa}/{sb}", na.show(), nb.show(), if na == nb { "SAME" } else { "DIFF" }, carries(&na), carries(&nb));
            }
        })
    })
}

/// A shift of a bitwise not distributes over xor (`subnot` makes the not an xor, then `shrdistxor`), so both sides reach the
/// same xor of shifted atoms without a whole-term machine proof.
#[test]
pub fn shifts_of_a_not_distribute_without_a_machine_proof() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        for (a, b) in [
            ("shr1(sub(-1, xor(x, y)), 0)", "xor(shr1(y, 0), xor(shr1(-1, 0), shr1(x, 0)))"),
            ("shr1(xor(xor(x, y), -1), 0)", "shr1(xor(sub(-1, x), y), 0)"),
        ] {
            let (proof, spent) = job.spent(|job| rewrite_law(job, 4, 2, &parse_term(a), &parse_term(b)));
            let (p, s) = proof.unwrap_or_else(|| panic!("{a} = {b}"));
            job.lemmas.ck(a, &p, &s);
            assert_eq!(spent.fallbacks, 0, "{a} = {b} needed a machine proof");
        }
    })
}

/// Kernel check of a rule set (search note section 75): every law of `CHECK_LAWFILE`
/// that `rewrite_law` proves under the built-in rules (less `ABLATE`) plus the rules in `CHECK_RULES` is
/// checked by the kernel at width 4; prints how many were proved, how many without a whole-term machine proof, and per law
/// `MACHINE <count> <law>` for the others, `NONE <law>` for one not proved and `EXHAUSTED <law>` for one that used up the step budget.
pub(super) fn rule_set_kernel_check() {
    run_rule_set_kernel_check()
}

/// Where the kernel's work goes under a rule set: like `rule_set_kernel_check` (same `CHECK_RULES` and `CHECK_LAWFILE`), but
/// reports, for the laws proved by rules alone ("rules"), by rules and the join with no whole-term machine proof ("joined"), and
/// for those that needed one ("machine"), the count, the
/// time to build the proof, the time for the kernel to check it, and its size (unique nodes / nodes per occurrence); then the same
/// for the proofs of the rules themselves, which a conversion rule or a one-time admission would pay once.
pub(super) fn proof_cost_split() {
    run_proof_cost_split()
}

/// Closed terms equal to 0, -1 or 1 normalize to `0`, `-1`, `sub(0, -1)` with no machine proof (by the rules and the class table; a
/// constant-folding step of its own was removed as redundant).
#[test]
pub fn closed_terms_fold_to_constants() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        for (a, b) in [("sub(-1, add(-1, -1))", "sub(0, -1)"), ("sub(add(0, 0), -1)", "sub(0, -1)"), ("xor(-1, -1)", "0"), ("add(-1, add(-1, sub(0, -1)))", "-1")] {
            let (t1, t2) = (parse_term(a), parse_term(b));
            let (proof, spent) = job.spent(|job| rewrite_law(job, 4, 1, &t1, &t2));
            let (p, ty) = proof.unwrap_or_else(|| panic!("{a} = {b} not proved"));
            job.lemmas.ck(a, &p, &ty);
            assert_eq!(spent.fallbacks, 0, "{a} = {b} needed a machine proof");
        }
    })
}

// --- Proposal yield (docs/tier-cycle/, "Per-proposal credit"): what a proposer's samples are worth to the kernel ---

/// The kernel's cost for a true law under the installed rules: whole-term machine proofs and rule steps (of a `LAW_STEPS` budget) that
/// `rewrite_law` used, and whether it proved the law at all. The difficulty grade a proposer is scored by.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
#[cfg(test)]
pub struct Cost {
    pub fallbacks: u64,
    pub steps: i64,
    pub proved: bool,
}

#[cfg(test)]
impl Cost {
    /// The band the miner learns from: laws that still need a machine proof (the ones M counts), or were not proved.
    pub fn hard(&self) -> bool {
        !self.proved || self.fallbacks > 0
    }
}

/// The `Cost` of `t1 = t2` under the job's rules (a `LAW_STEPS` budget, width 4).
#[cfg(test)]
pub fn law_cost(job: &mut Job, kv: usize, t1: &Term, t2: &Term) -> Cost {
    let (proved, spent) = job.measured(LAW_STEPS, |job| rewrite_plan(job, 4, kv, t1, t2).is_some());
    Cost { fallbacks: spent.fallbacks, steps: spent.steps, proved }
}

/// Per-proposal credit for a mined library `rules` (docs/tier-cycle/, "Per-proposal credit"). Each rule's held-out gain is how many more `held` laws are hard
/// without it; a proposal uses a rule when it is cheap under `rules` but hard without that rule; each rule's gain is split evenly over
/// the proposals that use it. Returns the per-rule gains, the per-rule user counts and the per-proposal credits.
#[cfg(test)]
pub fn proposal_credit(job: &mut Job, rules: &[(Term, Term)], kv: usize, held: &[(Term, Term)], props: &[(Term, Term)]) -> (Vec<i64>, Vec<usize>, Vec<f64>) {
    let hard = |job: &mut Job, set: &[(Term, Term)], laws: &[(Term, Term)]| -> Vec<bool> {
        job.with_mined(set.to_vec(), |job| laws.iter().map(|(a, b)| law_cost(job, kv, a, b).hard()).collect())
    };
    let count = |v: &[bool]| v.iter().filter(|h| **h).count() as i64;
    let (held_all, props_all) = (count(&hard(job, rules, held)), hard(job, rules, props));
    let (mut gains, mut users, mut credit) = (vec![], vec![], vec![0.0; props.len()]);
    for i in 0..rules.len() {
        let without: Vec<(Term, Term)> = rules.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, r)| *r).collect();
        let gain = count(&hard(job, &without, held)) - held_all;
        let uses: Vec<usize> = hard(job, &without, props).iter().zip(&props_all).enumerate().filter(|(_, (h, h_all))| **h && !**h_all).map(|(p, _)| p).collect();
        for &p in &uses {
            credit[p] += gain as f64 / uses.len() as f64;
        }
        gains.push(gain);
        users.push(uses.len());
    }
    (gains, users, credit)
}

/// Credit for the proposals in `CREDIT_LAWS` (`lhs = rhs` lines) from the library `CHECK_RULES` mined on them, against the held-out
/// laws of `CHECK_LAWFILE`. Prints a `CREDIT rule` line per rule (held-out gain,
/// users) and a `CREDIT total` line; `CREDIT_OUT` saves `credit<TAB>law` per proposal.
#[test]
#[ignore]
pub fn proposal_credit_report() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (installed, rules, kv, laws) = check_laws(job);
        job.with_rules(installed.counting(true), |job| {
            let held: Vec<(Term, Term)> = laws.into_iter().map(|(_, a, b)| (a, b)).collect();
            let props = read_laws(&job.setup().var("CREDIT_LAWS").unwrap());
            let (gains, users, credit) = proposal_credit(job, &rules, kv, &held, &props);
            for (i, (l, r)) in rules.iter().enumerate() {
                println!("CREDIT rule {} -> {}: held-out gain {}, used by {} proposals", l.show(), r.show(), gains[i], users[i]);
            }
            let m0 = job.with_mined(vec![], |job| held.iter().filter(|(a, b)| law_cost(job, kv, a, b).hard()).count());
            let m1 = held.iter().filter(|(a, b)| law_cost(job, kv, a, b).hard()).count();
            let credited = credit.iter().filter(|c| **c != 0.0).count();
            println!(
                "CREDIT total: held-out M {m0} -> {m1} (gain {}), sum of rule gains {}, attributed {:.1}, {credited} of {} proposals credited",
                m0 as i64 - m1 as i64,
                gains.iter().sum::<i64>(),
                credit.iter().sum::<f64>(),
                props.len()
            );
            if let Some(out) = job.setup().var("CREDIT_OUT") {
                let text: String = props.iter().zip(&credit).map(|((a, b), c)| format!("{c:.3}\t{} = {}\n", a.show(), b.show())).collect();
                std::fs::write(out, text).unwrap();
            }
        })
    })
}

/// A rule's credit goes to the proposal that needs it, in proportion to its held-out gain.
#[test]
pub fn proposal_credit_goes_to_rule_users() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let counting = job.rules().counting(true);
        job.with_rules(counting, |job| {
            let law = |s: &str| s.split_once(" = ").map(|(a, b)| (parse_term(a), parse_term(b))).unwrap();
            let rules = parse_rules("lt(x, sub(x, y)) -> lt(x, y)\n");
            // the proposal and the held-out law are both closed by the rule only if the built-in rules do not already close them
            let (p, h) = (law("lt(x, sub(x, y)) = lt(x, y)"), law("lt(z, sub(z, x)) = lt(z, x)"));
            let (gains, users, credit) = proposal_credit(job, &rules, 3, &[h], &[p, law("add(x, y) = add(y, x)")]);
            assert_eq!(gains.len(), 1);
            assert_eq!(credit[1], 0.0, "a proposal that does not use the rule gets nothing");
            assert_eq!(credit[0], if users[0] == 1 { gains[0] as f64 } else { 0.0 });
        })
    })
}
