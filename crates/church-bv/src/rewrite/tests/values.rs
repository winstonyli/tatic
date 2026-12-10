use super::*;

#[test]
pub fn bitwise_law_proves_true_laws_and_rejects_false_ones() {
    let v = |i: usize| Term::v(i);
    let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
    for n in [1usize, 2, 4] {
        for (name, t1, t2) in [
            ("and x y = and y x", op(AND, v(0), v(1)), op(AND, v(1), v(0))),
            ("xor x x = 0", op(XOR, v(0), v(0)), Term::ZERO),
            ("or x -1 = -1", op(OR, v(0), Term::ONES), Term::ONES),
            ("and x (or x y) = x", op(AND, v(0), op(OR, v(0), v(1))), v(0)),
        ] {
            let (p, s) = bitwise_law(n, &t1, &t2);
            ck(&format!("{name} at n={n}"), &p, &s);
        }
        for (name, t1, t2) in [("and x y = or x y", op(AND, v(0), v(1)), op(OR, v(0), v(1))), ("xor x x = -1", op(XOR, v(0), v(0)), Term::ONES)] {
            let (p, s) = bitwise_law(n, &t1, &t2);
            assert!(holds(&p, &s).is_err(), "false law `{name}` must be rejected at n={n}");
        }
    }
}

#[test]
fn value_memo_matches_interp() {
    // the screen as it was before `ValueMemo`: both sides evaluated on each tuple in turn
    fn old_counterexample(a: &Term, b: &Term, n: usize, k: usize, tries: usize) -> Option<Vec<u128>> {
        let mask = low_bits(n);
        let mut seed = 0x9e37_79b9_7f4a_7c15u128;
        (0..tries).find_map(|i| {
            let vals: Vec<u128> = (0..k)
                .map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    match i {
                        0 => 0,
                        1 => mask,
                        _ => (seed >> 40) & mask,
                    }
                })
                .collect();
            (a.interp(n, &vals) != b.interp(n, &vals)).then_some(vals)
        })
    }
    let ts: Vec<Term> = PIN_SOURCE.iter().map(|s| parse_term(s)).chain([Term::ZERO, Term::ONES]).collect();
    let k = ts.iter().map(|t| t.max_var() + 1).max().unwrap();
    for n in [1, 4, 64, 128] {
        for a in &ts {
            for b in &ts {
                // 2 tries are the corners alone, where many distinct terms agree: a screen past `tries` would differ
                for tries in [2, 16, SCREEN_INPUTS] {
                    let old = old_counterexample(a, b, n, k, tries);
                    assert_eq!(a.differs_in(b, n, k, tries), old.is_some());
                    assert_eq!(a.counterexample_in(b, n, k, tries), old, "{} vs {} at {n}", a.show(), b.show());
                }
            }
        }
    }
    let mut memo = ValueMemo::exhaustive(3, 2);
    for t in ts.iter().filter(|t| t.max_var() < 2) {
        let want: Vec<u8> = (0..64u128).map(|i| t.interp(3, &[i & 7, i >> 3]) as u8).collect();
        assert_eq!(memo.values(t), want, "{}", t.show());
    }
}

/// `exhaustive`'s inputs are built once per width and variable count and shared (`bitwise_holds` asks for five widths
/// on every call).
#[test]
fn exhaustive_inputs_are_built_once() {
    let (a, b, c) = (ValueMemo::exhaustive(3, 2), ValueMemo::exhaustive(3, 2), ValueMemo::exhaustive(3, 3));
    assert_eq!(a.vars.as_ptr(), b.vars.as_ptr());
    assert_ne!(a.vars.as_ptr(), c.vars.as_ptr());
}

/// Every operator through `zip_op`, on byte and `u128` vectors, against the operator worked out a bit at a time (a ripple
/// carry for add, sub and lt): all pairs of inputs at widths 1 to 8, sampled ones at wider widths on `u128` only.
#[test]
fn operators_match_a_bit_at_a_time() {
    fn by_bits(o: usize, x: u128, y: u128, n: usize) -> u128 {
        let bit = |v: u128, i: usize| i < n && v >> i & 1 == 1;
        let name = OP_INFO[o].name;
        // add, and x - y as x + !y + 1, whose carry out says x >= y
        let mut carry = name == "sub" || name == "lt";
        let mut out = 0;
        for i in 0..n {
            let (a, b) = (bit(x, i), bit(y, i) != (name == "sub" || name == "lt"));
            let r = match OP_INFO[o].truth {
                Some(tt) => truth_bit(tt, a, b),
                None => match name {
                    "add" | "sub" | "lt" => {
                        let s = (a != b) != carry;
                        carry = a && b || carry && a != b;
                        s
                    }
                    "shl1" => i > 0 && bit(x, i - 1),
                    "shr1" => bit(x, i + 1),
                    _ => panic!("no bit-at-a-time {name}"),
                },
            };
            out |= (r as u128) << i;
        }
        if name == "lt" { !carry as u128 } else { out }
    }
    fn check<W: Word>(o: usize, n: usize, xs: &[u128], ys: &[u128]) {
        let (x, y): (Vec<W>, Vec<W>) = (xs.iter().map(|&v| W::of(v)).collect(), ys.iter().map(|&v| W::of(v)).collect());
        // from 1 the length is odd, so the loop's scalar tail runs after its vector body
        for s in [0, 1] {
            let mut out = vec![W::of(0); x.len() - s];
            zip_op(o, &mut out, &x[s..], &y[s..], low_bits(n));
            for (i, v) in out.iter().enumerate() {
                let (a, b) = (xs[s + i], ys[s + i]);
                assert_eq!(v.get(), by_bits(o, a, b, n), "{} {a} {b} at width {n} in {}", OP_INFO[o].name, std::any::type_name::<W>());
            }
        }
    }
    for o in 0..OP_INFO.len() {
        for n in 1..=8 {
            let (xs, ys): (Vec<u128>, Vec<u128>) = (0..1u128 << 2 * n).map(|i| (i & low_bits(n), i >> n)).unzip();
            check::<u8>(o, n, &xs, &ys);
            check::<u128>(o, n, &xs, &ys);
        }
        for n in [16, 64, 127, 128] {
            let m = low_bits(n);
            let mut seed = 0x9e37_79b9_7f4a_7c15u128;
            let vals: Vec<u128> = [0, 1, 2, m - 1, m, m >> 1, (m >> 1) + 1]
                .into_iter()
                .chain((0..25).map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    seed.reverse_bits() & m
                }))
                .collect();
            let (xs, ys): (Vec<u128>, Vec<u128>) = vals.iter().flat_map(|&a| vals.iter().map(move |&b| (a, b))).unzip();
            check::<u128>(o, n, &xs, &ys);
        }
    }
}

/// A variable's vector of another length would misalign the memo's blocks, and `fill` could then write past one.
#[test]
#[should_panic(expected = "variable vector of length 3, not 4")]
fn value_memo_refuses_a_variable_of_another_length() {
    ValueMemo::<u8>::new(8, 4, [vec![0; 4].into_boxed_slice(), vec![0; 3].into_boxed_slice()].into());
}

/// `fill_op` writes every cell of its output only when its inputs are as long.
#[test]
#[should_panic(expected = "zip inputs of lengths 4 and 3 into 4")]
fn zip_op_refuses_a_shorter_input() {
    zip_op(0, &mut [0u8; 4], &[1; 4], &[2; 3], low_bits(8));
}

/// Two terms get one value class exactly when they agree on every input, asked in any order (pairs that agree here:
/// add's operands swapped, `x ^ x` and `0`, `x & -1` and `x`, `(x + y) - y` and `x`, `x << 1` and `x + x`, and the
/// comparison `x < x` and `0`: a class is values only, so callers that keep comparisons apart key on that too).
#[test]
fn value_classes_are_exact() {
    let ts: Vec<Term> = ["x", "y", "z", "0", "-1", "add(x, y)", "add(y, x)", "xor(x, x)", "and(x, -1)", "or(x, 0)",
        "sub(add(x, y), y)", "shl1(x, 0)", "add(x, x)", "xor(x, y)", "or(and(x, y), xor(x, y))", "or(x, y)", "lt(x, y)",
        "lt(y, x)", "lt(x, x)"]
    .iter()
    .map(|s| parse_term(s))
    .collect();
    let mut memo = ValueMemo::exhaustive(4, 3);
    let classes: Vec<u32> = ts.iter().rev().map(|t| memo.class(t)).collect::<Vec<_>>().into_iter().rev().collect();
    let (mut equal, mut differ) = (0, 0);
    for (a, ca) in ts.iter().zip(&classes) {
        assert_eq!(memo.class(a), *ca, "{}'s class moved", a.show());
        for (b, cb) in ts.iter().zip(&classes) {
            let same = memo.values(a).to_vec() == memo.values(b);
            assert_eq!(ca == cb, same, "{} and {}", a.show(), b.show());
            (equal, differ) = if same { (equal + 1, differ) } else { (equal, differ + 1) };
        }
    }
    assert!(equal > ts.len() && differ > 0);
}

/// `value_classes` groups terms as the memo's `class` does, whatever slice of the inputs it holds at a time: each term's
/// class is the first term with its values (a repeated term included).
#[test]
fn value_classes_in_slices_match_the_memo() {
    let named: Vec<Term> =
        ["add(x, y)", "add(y, x)", "xor(x, x)", "0", "sub(add(x, y), y)", "x", "lt(x, y)", "lt(x, x)", "shl1(x, 0)", "add(x, x)", "x", "z", "-1", "or(x, -1)"].iter().map(|s| parse_term(s)).collect();
    for (ts, n, nv) in [(named, 4, 3), (terms(2, true), 3, 2), (terms(3, false), 4, 3), (vec![Term::v(0)], 4, 3), (vec![], 4, 3)] {
        let mut memo = ValueMemo::exhaustive(n, nv);
        let mut first: hashbrown::HashMap<u32, u32> = Default::default();
        let want: Vec<u32> = ts.iter().enumerate().map(|(i, t)| *first.entry(memo.class(t)).or_insert(i as u32)).collect();
        assert!(ts.len() < 2 || want.iter().enumerate().any(|(i, c)| *c != i as u32), "no two terms agree");
        assert_eq!(value_classes(&ts, n, nv), want);
        for slice in [1, 2, 16, 64, 1 << 12, 1 << 20] {
            assert_eq!(value_classes_by(&ts, n, nv, slice), want, "{slice} inputs at a time, width {n}");
        }
    }
}

/// `bitwise_holds` gives the per-tuple loop's answer (the one `verdict` and `prove_eq` ran before it) on add-free pairs.
#[test]
fn bitwise_holds_is_the_per_tuple_check() {
    let ts: Vec<Term> = ["x", "y", "0", "-1", "and(x, y)", "or(x, y)", "xor(x, y)", "xor(x, -1)", "shl1(x, 0)", "shr1(x, 0)",
        "shl1(and(x, y), 0)", "and(shl1(x, 0), shl1(y, 0))", "shr1(shl1(x, 0), 0)", "and(x, shr1(shl1(x, 0), 0))",
        "shr1(xor(x, z), 0)", "xor(shr1(x, 0), shr1(z, 0))", "or(and(x, y), and(x, z))", "and(x, or(y, z))"]
    .iter()
    .map(|s| parse_term(s))
    .collect();
    let old = |a: &Term, b: &Term, k: usize| {
        (1..=5usize).all(|w| (0..1u128 << (w * k)).all(|i| {
            let vals: Vec<u128> = (0..k).map(|v| (i >> (w * v)) & low_bits(w)).collect();
            a.interp(w, &vals) == b.interp(w, &vals)
        }))
    };
    let mut held = 0;
    for a in &ts {
        for b in &ts {
            let k = 1 + a.max_var().max(b.max_var());
            assert_eq!(bitwise_holds(a, b, k), old(a, b, k), "{} vs {}", a.show(), b.show());
            held += bitwise_holds(a, b, k) as usize;
        }
    }
    assert!(held > ts.len(), "some pairs other than a term with itself hold");
}
