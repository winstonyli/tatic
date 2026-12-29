use super::*;

/// `(proof, statement)` of `Pi x:Bv_n. GoodBv x -> Id(Bv_n, add x (lit rhs_lit), x)` using the
/// `add x 0 = x` proof; `rhs_lit != 0` gives a statement the proof must not check against.
pub fn add_zero_proof(n: usize, rhs_lit: u128) -> (Expr, Expr) {
    add_identity_proof(n, rhs_lit, false)
}

/// `left = true` proves `add zero x = x` instead (the literal is the first operand).
pub fn add_identity_proof(n: usize, rhs_lit: u128, left: bool) -> (Expr, Expr) {
    // `xor(a, false)` with the operands in the order `add` uses them
    let xf = move |a: Expr| if left { xor(f(), a) } else { xor(a, f()) };
    let carry = move |a: Expr, c: Expr| {
        if left { or(and(f(), a), and(c, xor(f(), a))) } else { or(and(a, f()), and(c, xor(a, f()))) }
    };
    let (p1, _) = bit_lemma(id(bool0(), xor(xf(var(0)), f()), var(0)), refl(t()), refl(f()));
    let (p2, _) = bit_lemma(id(bool0(), carry(var(0), f()), f()), refl(f()), refl(f()));

    // ctx of the step body: [x, g, a_0..a_(n-1), ga_0..ga_(n-1)], depth d = 2 + 2n
    let d = 2 + 2 * n;
    let a = |i: usize| var((d - 1 - (2 + i)) as u32);
    let ga = |i: usize| var((d - 1 - (2 + n + i)) as u32);
    // carries c_0 = false, c_(i+1) = carry(a_i, c_i), with proofs pc_i : Id(c_i, false)
    let mut c = vec![f()];
    let mut pc: Vec<Option<Expr>> = vec![None]; // None = c_0 is literally `false`
    for i in 0..n {
        let next = carry(a(i), c[i]);
        // carry(a_i, c_i) = carry(a_i, false) by c_i = false, then = false by the bit lemma
        let step_to_false = app2(p2, a(i), ga(i));
        let proof = match &pc[i] {
            None => step_to_false,
            Some(pci) => {
                let ai1 = shift(&a(i), 0, 1);
                let fmap = lam(bool0(), carry(ai1, var(0)));
                let rewritten = cong1(&bool0(), &bool0(), &fmap, c[i], f(), *pci);
                trans_proof(&bool0(), &next, &carry(a(i), f()), &f(), rewritten, step_to_false)
            }
        };
        c.push(next);
        pc.push(Some(proof));
    }
    // sum bits s_i = xor(xor(a_i, false), c_i) = a_i
    let mut s = Vec::new();
    let mut e = Vec::new();
    for i in 0..n {
        let s_i = xor(xf(a(i)), c[i]);
        let to_a = app2(p1, a(i), ga(i)); // xor(xf(a_i),f) = a_i
        let proof = match &pc[i] {
            None => to_a,
            Some(pci) => {
                let ai1 = shift(&a(i), 0, 1);
                let fmap = lam(bool0(), xor(xf(ai1), var(0)));
                let rewritten = cong1(&bool0(), &bool0(), &fmap, c[i], f(), *pci);
                trans_proof(&bool0(), &s_i, &xor(xf(a(i)), f()), &a(i), rewritten, to_a)
            }
        };
        s.push(s_i);
        e.push(proof);
    }
    let ys: Vec<Expr> = (0..n).map(a).collect();
    // f_n = \u_0..u_(n-1). \C k. k u_0 .. u_(n-1)   (ctx [u.., C, k]: k = var0, u_i = var(n+1-i))
    let fbody = bits_to_bv(n);
    let body = cong_n(&bool0(), &bv_ty(n), &fbody, &s, &ys, e);
    let mut step = body;
    for _ in 0..n {
        step = lam(app(good_bool(), var(n as u32 - 1)), step);
    }
    for _ in 0..n {
        step = lam(bool0(), step);
    }
    let rhs = lit(n, rhs_lit);
    let sum = |x: Expr, r: Expr| if left { app2(add(n), r, x) } else { app2(add(n), x, r) };
    let motive = lam(bv_ty(n), id(bv_ty(n), sum(var(0), rhs), var(0)));
    let proof = lam(bv_ty(n), lam(app(good_bv(n), var(0)), app2(var(0), motive, step)));
    let stmt = pi(bv_ty(n), arrow(app(good_bv(n), var(0)), id(bv_ty(n), sum(var(0), rhs), var(0))));
    (proof, stmt)
}

/// `table_body`'s memo (keyed on the truth table) gives one closed lambda for one truth table however the rows are given, a
/// different one for another table, and the right values. (Hash-consing makes a rebuilt lambda pointer-equal too, so this
/// checks the key, not that the memo is hit; the speed is in docs/tier-cycle/, "Truth tables built once".)
#[test]
fn table_bodies_are_shared_per_truth_table() {
    tatic_kernel::scoped(|| {
        // rows in `index_of` order: the first variable is the most significant bit of the row index
        let a = table_body(vec![false, true, true, false]);
        let b = table_body((0..4usize).map(|i| (i >> 1 & 1) != (i & 1)).collect());
        assert!(tatic_kernel::node_key(&a) == tatic_kernel::node_key(&b));
        let c = table_body(vec![false, false, true, false]);
        assert!(tatic_kernel::node_key(&a) != tatic_kernel::node_key(&c));
        for (e, args, want) in [(&a, [t(), f()], true), (&b, [f(), f()], false), (&c, [t(), f()], true)] {
            assert_eq!(tatic_kernel::normalize(&apps(*e, args.to_vec())), bit(want));
        }
    })
}

#[test]
pub fn add_zero_is_the_identity_on_a_symbolic_good_vector() {
    // per-bit lemma, stated against its own type
    let (p1, ty1) = bit_lemma(id(bool0(), xor(xor(var(0), f()), f()), var(0)), refl(t()), refl(f()));
    ck("sum bit", &p1, &ty1);
    // GoodBv is inhabited by canonical tuples (n = 2): good_mk = \a0 a1 ga0 ga1 P h. h a0 a1 ga0 ga1
    let n = 2;
    let good_mk = lam(bool0(), lam(bool0(), lam(app(good_bool(), var(1)), lam(app(good_bool(), var(1)),
        lam(arrow(bv_ty(n), sort(2)), lam(good_bv_step(n),
            app(app(app(app(var(0), var(5)), var(4)), var(3)), var(2))))))));
    let good_mk_ty = pi(bool0(), pi(bool0(), pi(app(good_bool(), var(1)), pi(app(good_bool(), var(1)),
        app(good_bv(n), church_tuple(&[var(3), var(2)]))))));
    ck("good_mk", &good_mk, &good_mk_ty);

    for n in [1usize, 2, 3, 4, 8] {
        let (proof, stmt) = add_zero_proof(n, 0);
        let t0 = Instant::now();
        ck(&format!("add x 0 = x at n={n}"), &proof, &stmt);
        println!("LEMMA n={n}: add x 0 = x checked in {:?}", t0.elapsed());
        // Mutation: the same proof must not prove `add x 1 = x`.
        let (proof1, stmt1) = add_zero_proof(n, 1);
        assert!(holds(&proof1, &stmt1).is_err(), "add x 1 = x must be rejected at n={n}");

        // Left identity: add zero x = x, by the same pattern with the operands swapped.
        let (lp, lstmt) = add_identity_proof(n, 0, true);
        let t1 = Instant::now();
        ck(&format!("add 0 x = x at n={n}"), &lp, &lstmt);
        println!("LEMMA n={n}: add 0 x = x checked in {:?}", t1.elapsed());
        let (lp1, lstmt1) = add_identity_proof(n, 1, true);
        assert!(holds(&lp1, &lstmt1).is_err(), "add 1 x = x must be rejected at n={n}");
    }
}

/// Scaling gate: the `add x 0 = x` proof's size (nodes counted once per allocation) must keep growing
/// by no more than 4.5x per doubling of the width, and stay under a fixed size at n=64. Both were
/// breached by an unshared shift in `cong_n`/`trans_proof` (design doc sections 54-56: 8x per doubling,
/// 1.58M nodes at n=64, against 3.0x and 288k now). A new proof builder that copies where it should
/// share fails here, not months later in a timing.
#[test]
pub fn add_zero_proof_size_scales_gently() {
    let size = |n: usize| tatic_kernel::term_sizes(&add_zero_proof(n, 0).0).0;
    let (s16, s32, s64) = (size(16), size(32), size(64));
    assert!(s32 as f64 / s16 as f64 <= 4.5, "n=16 -> 32: {s16} -> {s32} nodes");
    assert!(s64 as f64 / s32 as f64 <= 4.5, "n=32 -> 64: {s32} -> {s64} nodes");
    assert!(s64 <= 400_000, "n=64: {s64} nodes");
}

#[test]
pub fn add_is_commutative_on_symbolic_good_vectors() {
    // n=16 guards the failure path: rejecting a false statement once printed its terms as trees, which
    // took minutes at this width (doc section 82).
    for n in [1usize, 2, 4, 16] {
        let (proof, stmt) = add_comm_proof(n, false);
        let t0 = Instant::now();
        ck(&format!("add x y = add y x at n={n}"), &proof, &stmt);
        println!("COMM n={n}: checked in {:?}", t0.elapsed());
        // Mutation: `add x y = add x x` must be rejected, by its own proof and by this one.
        let (wp, ws) = add_comm_proof(n, true);
        assert!(holds(&wp, &ws).is_err(), "wrong statement must be rejected at n={n}");
        assert!(holds(&proof, &ws).is_err(), "add x y = add x x must be rejected at n={n}");
    }
}

/// A large check must not churn stack segments: before `check_in` ran large checks on one big
/// segment, n=256 switched about 11,000 times and n=512 over 65,000 (doc sections 76 and 77), each a
/// Windows fiber. Ignored because n=256 is slow in a debug build; run with `--release`.
#[test]
#[ignore]
pub fn a_large_check_does_not_churn_stack_segments() {
    let (proof, stmt) = add_zero_proof(256, 0);
    let before = tatic_kernel::segment_switches();
    ck("n=256", &proof, &stmt);
    let switches = tatic_kernel::segment_switches() - before;
    println!("segment switches in the n=256 check: {switches}");
    assert!(switches < 100, "{switches} stack segment switches in one check");
}

#[test]
pub fn good_lit_is_a_witness_of_its_literal() {
    for n in [1usize, 4, 8] {
        let mask = low_bits(n);
        for v in [0u128, 1, 5 & mask, mask] {
            ck("good_lit", &good_lit(n, v), &app(good_bv(n), lit(n, v)));
        }
    }
}

#[test]
pub fn lt_witness_checks() {
    for n in [1usize, 4] {
        let (p, ty) = good_lt_word(n);
        ck(&format!("good_lt_word n={n}"), &p, &ty);
    }
}

#[test]
pub fn add_preserves_goodness() {
    for (name, op, tab) in [
        ("and", &(|a, b| and(a, b)) as &dyn Fn(Expr, Expr) -> Expr, &(|a: bool, b: bool| a && b) as &dyn Fn(bool, bool) -> bool),
        ("or", &|a, b| or(a, b), &|a, b| a || b),
        ("xor", &|a, b| xor(a, b), &|a, b| a != b),
    ] {
        let (p, ty) = good2(op, tab);
        ck(&format!("good_{name}"), &p, &ty);
    }
    // a wrong truth table must be rejected
    let (p, ty) = good2(&|a, b| and(a, b), &|a, b| a || b);
    assert!(holds(&p, &ty).is_err(), "and with the or table must be rejected");
    for n in [1usize, 2, 4, 8, 32] {
        tatic_kernel::scoped(|| {
            let (p, ty) = good_add(n);
            let t0 = Instant::now();
            ck(&format!("good_add n={n}"), &p, &ty);
            println!("GOOD-ADD n={n}: checked in {:?}", t0.elapsed());
        })
    }
}

/// Width scaling of the `good_add` proof (design doc section 89).
#[test]
#[ignore]
pub fn bv_lemma_scaling_good_add() {
    for n in [32usize, 64, 128] {
        tatic_kernel::scoped(|| {
            let t0 = Instant::now();
            let (p, s) = good_add(n);
            let built = t0.elapsed();
            let t1 = Instant::now();
            ck("good_add", &p, &s);
            println!("SCALE-GOODADD n={n}: build {built:?}, check {:?}", t1.elapsed());
        })
    }
}

#[test]
pub fn add_is_associative_on_symbolic_good_vectors() {
    for n in [1usize, 2, 4] {
        let (p, s) = add_assoc_proof(n, false);
        ck(&format!("add assoc n={n}"), &p, &s);
        let (p, s) = add_assoc_proof(n, true);
        assert!(holds(&p, &s).is_err(), "add (add x y) z = add x (add y y) must be rejected at n={n}");
    }
}

// v1: `lemma_tree` splits the lead bits first, then wraps to 0, and stops below a node its cut closes
#[test]
fn lemma_tree_splits_the_lead_first_and_stops_at_a_cut() {
    let seen = std::cell::RefCell::new(vec![]);
    let cut = |vals: &[Option<bool>], _: &[Expr]| {
        seen.borrow_mut().push(vals.to_vec());
        (vals[2] == Some(false)).then(t)
    };
    let body = |v: &[Expr]| id(bool0(), v[0], v[0]);
    lemma_tree(3, 2, &body, &|_| t(), Some(&cut));
    let seen = seen.into_inner();
    let (n, s, f) = (None, Some(true), Some(false));
    // the root, then bit 2, then bit 0 (the lead wraps), then bit 1
    assert_eq!(seen[..4], [vec![n, n, n], vec![n, n, s], vec![s, n, s], vec![s, s, s]]);
    // the false branch of bit 2 is cut at once: one visit there, nothing below it
    assert_eq!(seen.iter().filter(|v| v[2] == f).collect::<Vec<_>>(), [&vec![n, n, f]]);
}

/// The adder formulas the trait builds from gates (`sum3`, `maj`) compute a full adder's sum and carry over `Gb`.
#[test]
fn good_ops_match_plain_gates() {
    tatic_kernel::scoped(|| {
        let bits = [false, true];
        for (a, b, c) in bits.iter().flat_map(|&a| bits.iter().flat_map(move |&b| bits.map(|c| (a, b, c)))) {
            let [ga, gb, gc] = [a, b, c].map(|v| GoodOps.konst(v));
            assert!(tatic_kernel::normalize(&GoodOps.sum3(&ga, &gb, &gc).e) == bit(a ^ b ^ c));
            assert!(tatic_kernel::normalize(&GoodOps.maj(&ga, &gb, &gc).e) == bit((a & b) | (c & (a ^ b))));
        }
    })
}

/// Each of the 16 truth tables builds a circuit that computes it and a witness the kernel checks against `good2`'s type.
#[test]
fn every_truth_table_builds_a_checked_gate() {
    for tt in 0u8..16 {
        tatic_kernel::scoped(|| {
            for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
                assert!(tatic_kernel::normalize(&gate_app(tt, bit(a), bit(b))) == bit(truth_bit(tt, a, b)), "{tt:#06b} at {a} {b}");
            }
            let (_, ty) = good2(&|a, b| gate_app(tt, a, b), &|a, b| truth_bit(tt, a, b));
            ck(&format!("gate_witness {tt:#06b}"), &gate_witness(tt), &ty);
        })
    }
}

/// Build and check time of one lemma at the widths in `env` (comma separated, else `default`), each built and checked
/// inside one `scoped` call so the proof is interned as it is built (design doc section 69); `NO_SCOPE=1` is the
/// unscoped control. Prints `<label> n=..: build .., check .., proof dag=..`. `lemma_times.sh` (in the gitignored `scripts/experiments/`, kept on one machine)
/// runs the callers by name.
fn scaling_scoped(label: &str, env: &str, default: &str, build: impl Fn(usize) -> (Expr, Expr)) {
    let job = &Job::new(Setup::process());
    let ns: Vec<usize> = job.setup().var(env).unwrap_or(default).split(',').map(|v| v.trim().parse().unwrap()).collect();
    for n in ns {
        let body = || {
            let t0 = Instant::now();
            let (proof, stmt) = build(n);
            let built = t0.elapsed();
            let t1 = Instant::now();
            job.lemmas.ck(&format!("n={n}"), &proof, &stmt);
            println!("{label} n={n}: build {built:?}, check {:?}, proof dag={}", t1.elapsed(), tatic_kernel::term_sizes(&proof).0);
        };
        if job.setup().flag("NO_SCOPE", false) { body() } else { tatic_kernel::scoped(body) }
    }
}

/// `add x 0 = x` (`scaling_scoped`, widths `ZERO_NS`).
#[test]
#[ignore]
pub fn add_zero_lemma_scaling_scoped() {
    scaling_scoped("SCOPED", "ZERO_NS", "8,16,32,64,128,256,512", |n| add_zero_proof(n, 0));
}

/// `add x y = add y x` (`scaling_scoped`, widths `COMM_NS`; design doc section 81).
#[test]
#[ignore]
pub fn add_comm_scaling_scoped() {
    scaling_scoped("COMM-SCOPED", "COMM_NS", "8,16,32,64", |n| add_comm_proof(n, false));
}

/// One check of the universal `add x 0 = x` lemma for profiling (`SAMPLY.md`), with no timing: width `PROFILE_N`
/// (default 64); built and checked inside one `scoped` call with `PROFILE_SCOPED=1`; on a thread with a
/// `PROFILE_STACK_MB` stack when set (1024 keeps `grow` from ever needing a new segment). The profiling task passes no
/// environment, so these go in `<exe>.env` beside the profiled exe.
#[test]
#[ignore]
pub fn profile_add_zero() {
    let setup = Setup::process();
    let (n, scoped, stack_mb) = (setup.or("PROFILE_N", 64usize), setup.flag("PROFILE_SCOPED", false), setup.or("PROFILE_STACK_MB", 0usize));
    let run = move || {
        let check = || {
            let (proof, stmt) = add_zero_proof(n, 0);
            ck(&format!("profile n={n}"), &proof, &stmt)
        };
        if scoped { tatic_kernel::scoped(check) } else { check() }
    };
    if stack_mb == 0 { run() } else { std::thread::Builder::new().stack_size(stack_mb << 20).spawn(run).unwrap().join().unwrap() }
}

/// `add (add x y) z = add x (add y z)` (`scaling_scoped`, widths `ASSOC_NS`).
#[test]
#[ignore]
pub fn add_assoc_scaling_scoped() {
    scaling_scoped("ASSOC-SCOPED", "ASSOC_NS", "8,16,32,64", |n| add_assoc_proof(n, false));
}
