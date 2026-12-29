use super::*;

fn run(n: usize) {
    {
        let ad = add(n);
        let t0 = Instant::now();
        assert!(is_ok(typecheck(&bv_ty(n))));
        let tc0 = Instant::now();
        assert!(is_ok(typecheck(&ad)), "add typechecks at n={n}");
        println!("  typecheck add: {:?}", tc0.elapsed());
        let mask = if n == 64 { u64::MAX as u128 } else { (1u128 << n) - 1 };
        let cases: [(u128, u128); 4] = [(0, 0), (1, 1), (0xFF, 1), (0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210)];
        for (x, y) in cases {
            let (x, y) = (x & mask, y & mask);
            let got = app2(ad, lit(n, x), lit(n, y));
            let e0 = Instant::now();
            assert!(def_eq(&got, &lit(n, (x + y) & mask)), "add n={n} {x:#x}+{y:#x}");
            println!("  def_eq one add: {:?}", e0.elapsed());
            assert!(!def_eq(&got, &lit(n, (x + y + 1) & mask)), "must reject wrong sum n={n}");
        }
        println!("church bv n={n}: typecheck + 4 adds in {:?}", t0.elapsed());
    }
}

/// A cached gate is the table's node in its scope (a fresh build interns to the same children), shared between uses, and
/// rebuilt in a new scope, where the rebuild finds the copy `scoped` persisted from the first one.
#[test]
fn constants_are_built_once_per_generation() {
    let kids = |e: &Expr| match e.node() {
        tatic_kernel::Node::Lam(a, b) => (a, b),
        _ => panic!("a gate is a lambda"),
    };
    let fresh = || bool2(app3(var(4), var(2), app3(var(3), var(2), var(1), var(0)), var(0)));
    let first = tatic_kernel::scoped(|| {
        let (a, b, c) = (kids(&gate_circuit(AND_TRUTH)), kids(&gate_circuit(AND_TRUTH)), kids(&fresh()));
        assert!(tatic_kernel::node_key(&a.1) == tatic_kernel::node_key(&b.1) && tatic_kernel::node_key(&a.1) == tatic_kernel::node_key(&c.1));
        gate_circuit(AND_TRUTH)
    });
    let first = kids(&first);
    tatic_kernel::scoped(|| {
        let (a, c) = (kids(&gate_circuit(AND_TRUTH)), kids(&fresh()));
        assert!(tatic_kernel::node_key(&a.1) == tatic_kernel::node_key(&first.1), "rebuilt onto the persisted copy");
        assert!(tatic_kernel::node_key(&a.1) == tatic_kernel::node_key(&c.1) && a.1 == first.1);
    })
}

/// Two build functions are two entries; one build function is one entry however often it is called.
#[test]
fn constants_are_keyed_by_their_build_function() {
    tatic_kernel::scoped(|| {
        let (a, b) = (constant(|| lam(bool0(), var(0))), constant(|| lam(bool0(), lam(bool0(), var(1)))));
        assert!(a == lam(bool0(), var(0)) && b == lam(bool0(), lam(bool0(), var(1))), "a second build function got the first's term");
        let k = || lam(sort(0), var(0));
        assert!(tatic_kernel::node_key(&constant(k)) == tatic_kernel::node_key(&constant(k)));
    })
}

/// `karrow`, built binder by binder, is the `arrow` chain it stands for.
#[test]
fn karrow_is_the_arrow_chain() {
    tatic_kernel::scoped(|| {
        let mut chain = var(0);
        for n in 0..=64 {
            assert!(karrow(n) == chain, "karrow({n})");
            chain = arrow(bool0(), chain);
        }
    })
}

#[test]
pub fn church_bitvector_add_computes_by_conv_at_8_bits() {
    run(8);
}

#[test]
pub fn eq_bv_computes_on_literals() {
    for n in [1usize, 4, 8] {
        let ty = pi(bv_ty(n), pi(bv_ty(n), bool0()));
        ck("eq_bv type", &eq_bv(n), &ty.clone());
        let mask = low_bits(n);
        for (x, y) in [(0u128, 0u128), (1, 1), (mask, mask), (0, 1), (1, 0), (mask, 0), (0b101 & mask, 0b100 & mask)] {
            let got = app2(eq_bv(n), lit(n, x), lit(n, y));
            assert!(def_eq(&got, &bit(x == y)), "eq {x} {y} at n={n}");
        }
    }
}

// ---- Conjecture miner (design note 2026-10-01-search-execution-blend-design.md, sections 7-9).
// Terms over x, y (and z) are *run* on every tuple of n-bit literals by the kernel (`normalize`); terms with
// the same results are conjectured equal; each conjecture is then *checked*: by the matching library
// generator, or by a generic builder (`bitwise_law`) that has no template for the particular lemma.

/// `Op::RemS` on literals against Rust's `wrapping_rem` (and `x % 0 = x`, which `eval` rejects and wasm traps on).
fn rem_ref(n: usize, a: u128, b: u128) -> u128 {
    let sext = |v: u128| ((v << (128 - n)) as i128) >> (128 - n);
    let (x, y) = (sext(a), sext(b));
    (if y == 0 { x } else { x.wrapping_rem(y) } as u128) & low_bits(n)
}

#[test]
pub fn rem_s_computes_on_literals_n8_sample() {
    let n = 8;
    let ty = pi(bv_ty(n), pi(bv_ty(n), bv_ty(n)));
    ck("rem_s type", &rem_s(n), &ty);
    let term = rem_s(n);
    let vals: Vec<u128> = (0..256u128).step_by(5).chain([0, 1, 2, 127, 128, 129, 254, 255]).collect();
    for &a in &vals {
        for &b in &vals {
            let got = app2(term.clone(), lit(n, a), lit(n, b));
            assert!(def_eq(&got, &lit(n, rem_ref(n, a, b))), "rem a={a:#x} b={b:#x}");
        }
    }
}

#[test]
#[ignore]
pub fn rem_s_computes_on_literals_n8_exhaustive() {
    let n = 8;
    let term = rem_s(n);
    for a in 0..256u128 {
        for b in 0..256u128 {
            let got = app2(term.clone(), lit(n, a), lit(n, b));
            assert!(def_eq(&got, &lit(n, rem_ref(n, a, b))), "rem a={a:#x} b={b:#x}");
        }
    }
}

#[test]
pub fn rem_s_computes_on_literals_n64_edges_and_random() {
    let n = 64;
    let term = rem_s(n);
    let vals: Vec<u64> = vec![0, 1, u64::MAX, i64::MIN as u64, i64::MAX as u64, 2, 3, (-7i64) as u64, 7, 1 << 32, (1 << 32) - 1];
    let mut x = 0x9E3779B97F4A7C15u64;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let mut pairs: Vec<(u64, u64)> = vals.iter().flat_map(|&a| vals.iter().map(move |&b| (a, b))).collect();
    for _ in 0..90 {
        let (a, b) = (next(), next());
        // vary magnitudes so quotients are neither always 0 nor always huge
        pairs.push((a, b >> (next() % 64)));
    }
    tatic_kernel::scoped(|| {
        for (a, b) in pairs {
            let got = app2(term.clone(), lit(n, a as u128), lit(n, b as u128));
            assert!(def_eq(&got, &lit(n, rem_ref(n, a as u128, b as u128))), "rem a={a:#x} b={b:#x}");
        }
    })
}

/// `div_s` on literals against Rust's `/` on the sign-extended operands, and `div_domain` against the pairs `/` accepts:
/// not `b = 0`, not `(MIN, -1)` of the width (the circuit is read only inside the domain).
#[test]
pub fn div_s_computes_on_literals_inside_its_domain_n8_sample() {
    let n = 8;
    let ty = pi(bv_ty(n), pi(bv_ty(n), bv_ty(n)));
    ck("div_s type", &div_s(n), &ty);
    let (term, dom) = (div_s(n), div_domain(n));
    let sext = |v: u128| ((v << (128 - n)) as i128) >> (128 - n);
    let vals: Vec<u128> = (0..256u128).step_by(5).chain([0, 1, 2, 127, 128, 129, 254, 255]).collect();
    for &a in &vals {
        for &b in &vals {
            let (x, y) = (sext(a), sext(b));
            let inside = y != 0 && !(x == -128 && y == -1);
            let got = app2(dom.clone(), lit(n, a), lit(n, b));
            assert!(def_eq(&got, &lit(1, inside as u128)), "domain a={a:#x} b={b:#x}");
            if inside {
                let got = app2(term.clone(), lit(n, a), lit(n, b));
                assert!(def_eq(&got, &lit(n, (x / y) as u128 & low_bits(n))), "div a={a:#x} b={b:#x}");
            }
        }
    }
}
