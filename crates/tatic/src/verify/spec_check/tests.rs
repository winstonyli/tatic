use crate::testing::op;
use super::*;

fn one_step(s: &TermStore, h: Hash, redex: Hash, claimed: Hash) -> Result<(), CheckError> {
    check(s, h, &[Step { kind: Kind::BetaV, redex }], claimed)
}

#[test]
fn accepts_beta_v_with_a_literal_argument() {
    // (\x. x + 1) 5  ->  5 + 1
    let mut s = TermStore::new();
    let (x, one, five) = (s.var(0), s.lit(1), s.lit(5));
    let body = s.prim(op("add"), x, one);
    let lam = s.abs(body);
    let r = s.app(lam, five);
    let want = s.prim(op("add"), five, one);
    assert_eq!(one_step(&s, r, r, want), Ok(()));
}

#[test]
fn accepts_beta_v_with_a_bound_variable_argument() {
    // \w. (\x. x + 1) w  ->  \w. w + 1. The redex's argument is free in
    // the redex but bound by \w in the source.
    let mut s = TermStore::new();
    let (v0, one) = (s.var(0), s.lit(1));
    let body = s.prim(op("add"), v0, one);
    let lam = s.abs(body);
    let r = s.app(lam, v0);
    let h = s.abs(r);
    let want = s.abs(body);
    assert_eq!(one_step(&s, h, r, want), Ok(()));
}

#[test]
fn rejects_an_open_source() {
    // (\x. x + 1) v3, with v3 unbound: `eval` gives UnboundVariable, so
    // v3 is not a value, and (\x. 0) v3 -> 0 would remove an error.
    let mut s = TermStore::new();
    let (x, one, v3) = (s.var(0), s.lit(1), s.var(3));
    let body = s.prim(op("add"), x, one);
    let lam = s.abs(body);
    let r = s.app(lam, v3);
    let want = s.prim(op("add"), v3, one);
    let err = one_step(&s, r, r, want).unwrap_err();
    assert_eq!((err.step, err.reason), (0, "source term has free variables"));
    // Under a binder too: \n. (\x. 0) v5, where v5 is Var(4) at top level.
    let (zero, v5) = (s.lit(0), s.var(5));
    let k0 = s.abs(zero);
    let r = s.app(k0, v5);
    let h = s.abs(r);
    let want = s.abs(zero);
    assert_eq!(one_step(&s, h, r, want).unwrap_err().reason, "source term has free variables");
    // Even an empty trace: the check is about the source.
    assert_eq!(check(&s, v3, &[], v3).unwrap_err().reason, "source term has free variables");
}

#[test]
fn accepts_a_capturing_lambda_substituted_under_a_binder() {
    // \w. (\g. \z. g z) (\y. y + w)  ->  \w. \z. (\y. y + w) z
    // Inside the argument's \y, w is Var(1). Under the new \z it is Var(2).
    let mut s = TermStore::new();
    let (v0, v1, v2) = (s.var(0), s.var(1), s.var(2));
    let gz = s.app(v1, v0);
    let inner = s.abs(gz);
    let caller = s.abs(inner);
    let arg_body = s.prim(op("add"), v0, v1);
    let arg = s.abs(arg_body);
    let r = s.app(caller, arg);
    let h = s.abs(r);
    let want_arg_body = s.prim(op("add"), v0, v2);
    let want_arg = s.abs(want_arg_body);
    let want_app = s.app(want_arg, v0);
    let want_z = s.abs(want_app);
    let want = s.abs(want_z);
    assert_eq!(one_step(&s, h, r, want), Ok(()));
}

#[test]
fn accepts_a_substitution_into_a_rec_body() {
    // (\x. rec f n. n + x) 7  ->  rec f n. n + 7
    // Inside the Rec's Abs, Var(0) = n, Var(1) = f and Var(2) = x.
    let mut s = TermStore::new();
    let (v0, v2, seven) = (s.var(0), s.var(2), s.lit(7));
    let add = s.prim(op("add"), v0, v2);
    let abs = s.abs(add);
    let rec = s.rec(abs);
    let lam = s.abs(rec);
    let r = s.app(lam, seven);
    let want_add = s.prim(op("add"), v0, seven);
    let want_abs = s.abs(want_add);
    let want = s.rec(want_abs);
    assert_eq!(one_step(&s, r, r, want), Ok(()));
}

#[test]
fn accepts_a_rec_and_a_lambda_as_values() {
    // (\x. x) V  ->  V, for V = \y. y and V = rec f n. n.
    let mut s = TermStore::new();
    let v0 = s.var(0);
    let id = s.abs(v0);
    let rec_abs = s.abs(v0);
    let rec = s.rec(rec_abs);
    for v in [id, rec] {
        let r = s.app(id, v);
        assert_eq!(one_step(&s, r, r, v), Ok(()));
    }
}

#[test]
fn rewrites_every_occurrence_in_one_step() {
    // R + R, where R = (\x. x) 1  ->  1 + 1
    let mut s = TermStore::new();
    let (v0, one) = (s.var(0), s.lit(1));
    let id = s.abs(v0);
    let r = s.app(id, one);
    let t = s.prim(op("add"), r, r);
    let want = s.prim(op("add"), one, one);
    assert_eq!(one_step(&s, t, r, want), Ok(()));
}

#[test]
fn an_empty_trace_accepts_only_the_source_term() {
    let mut s = TermStore::new();
    let (one, two) = (s.lit(1), s.lit(2));
    assert_eq!(check(&s, one, &[], one), Ok(()));
    assert_eq!(check(&s, one, &[], two).unwrap_err().reason, "replay does not end at the claimed term");
}

#[test]
fn rejects_a_non_value_argument() {
    // (\x. 0) A for A an App, a Prim and an If: none are values.
    let mut s = TermStore::new();
    let (v0, zero, one) = (s.var(0), s.lit(0), s.lit(1));
    let k0 = s.abs(zero);
    let id = s.abs(v0);
    let app = s.app(id, one);
    let div = s.prim(op("div"), one, zero);
    let iff = s.if_(one, one, zero);
    for a in [app, div, iff] {
        let r = s.app(k0, a);
        assert_eq!(one_step(&s, r, r, zero).unwrap_err().reason, "redex argument is not a value");
    }
}

#[test]
fn rejects_a_rec_in_head_position() {
    let mut s = TermStore::new();
    let (v0, one) = (s.var(0), s.lit(1));
    let abs = s.abs(v0);
    let rec = s.rec(abs);
    let r = s.app(rec, one);
    assert_eq!(one_step(&s, r, r, one).unwrap_err().reason, "redex head is not a lambda");
}

#[test]
fn rejects_a_redex_that_does_not_occur() {
    let mut s = TermStore::new();
    let (v0, one, two) = (s.var(0), s.lit(1), s.lit(2));
    let id = s.abs(v0);
    let elsewhere = s.app(id, one);
    assert_eq!(one_step(&s, two, elsewhere, one).unwrap_err().reason, "redex does not occur in the current term");
}

#[test]
fn rejects_a_correct_replay_with_the_wrong_claim() {
    let mut s = TermStore::new();
    let (v0, one, two) = (s.var(0), s.lit(1), s.lit(2));
    let id = s.abs(v0);
    let r = s.app(id, one);
    let err = one_step(&s, r, r, two).unwrap_err();
    assert_eq!((err.step, err.reason), (1, "replay does not end at the claimed term"));
}

#[test]
fn rejects_traces_and_terms_over_the_limits() {
    let mut s = TermStore::new();
    let (v0, one) = (s.var(0), s.lit(1));
    let id = s.abs(v0);
    let r = s.app(id, one);
    let long = vec![Step { kind: Kind::BetaV, redex: r };MAX_STEPS + 1];
    assert_eq!(check(&s, r, &long, one).unwrap_err().reason, "trace longer than MAX_STEPS");
    // A chain of MAX_NODES distinct Adds has more than MAX_NODES nodes.
    let mut big = one;
    for i in 0..MAX_NODES as i64 {
        let lit = s.lit(i + 2);
        big = s.prim(op("add"), big, lit);
    }
    assert_eq!(check(&s, big, &[], big).unwrap_err().reason, "source term larger than MAX_NODES");
}

#[test]
fn the_checker_imports_nothing_but_term() {
    crate::testing::independence::assert_independent("spec_check.rs", include_str!("../spec_check.rs"), &["specialise", "compile", "lower_wat"], &["lang::term"]);
}

/// Every distinct subterm of `t`.
fn subterms(s: &TermStore, t: Hash) -> Vec<Hash> {
    let mut seen = HashSet::new();
    let mut stack = vec![t];
    let mut out = Vec::new();
    while let Some(u) = stack.pop() {
        if seen.insert(u) {
            out.push(u);
            stack.extend(children(s.resolve(u)));
        }
    }
    out
}

/// `t` with its first `Var` or `Lit` leaf (in `subterms` order) bumped
/// by one, built in `s`. `None` if `t` has neither.
fn bump_one_leaf(s: &mut TermStore, t: Hash) -> Option<Hash> {
    let leaf = subterms(s, t).into_iter().find(|&u| matches!(s.resolve(u), Term::Var(_) | Term::Lit(_)))?;
    let bumped = match *s.resolve(leaf) {
        Term::Var(i) => s.var(i + 1),
        Term::Lit(n) => s.lit(n.wrapping_add(1)),
        _ => unreachable!(),
    };
    Some(replace_all(s, t, leaf, bumped, &mut HashMap::new()))
}

#[test]
fn every_mutated_certificate_is_rejected_unless_it_really_replays_to_its_claim() {
    // the corpus holds distribute steps for the mutants below to act on
    let dists = |name: &str| {
        crate::support::samples::corpus()
            .into_iter()
            .find(|(n, ..)| *n == name)
            .map(|(_, s, h)| crate::jit::specialise::specialise(&s, h).trace.iter().filter(|t| t.kind == Kind::Dist).count())
    };
    assert!(dists("tail_recursive_loop_with_if_between_closures_self_call_arg") > Some(0));
    assert!(
        crate::support::samples::corpus().into_iter().any(|(_, s, h)| crate::jit::specialise::specialise(&s, h).trace.iter().any(|t| t.kind == Kind::Fold)),
        "no corpus trace holds a fold step"
    );
    let mut counts = [0usize; 6];
    // How many mutants of each kind `check` accepted. For kinds 2 and
    // 3 that is allowed, but only when a second, independent replay
    // (`specialise::replay`, which never calls into this file)
    // confirms the mutant genuinely reaches the claim -- `check`
    // accepting is not itself proof of that, which is exactly the bug
    // a prior version of this test had (it compared the *original*,
    // unmutated trace against the claim, which is true by
    // construction and so could never fail).
    let mut tolerated = [0usize; 6];
    // the spines of kind 6 that put an operator argument under a `div`
    let mut partial_spines = 0usize;
    for (name, s, h) in crate::support::samples::corpus() {
        let sp = crate::jit::specialise::specialise(&s, h);
        if sp.trace.is_empty() {
            continue;
        }
        let t = &sp.trace;
        // 1. Drop a step.
        for i in 0..t.len() {
            let mut m = t.clone();
            m.remove(i);
            assert!(check(&s, h, &m, sp.term).is_err(), "{name}: dropping step {i} was accepted");
            counts[0] += 1;
        }
        // 2. Swap adjacent steps. Two steps on disjoint redexes commute,
        // so acceptance is allowed, but only if an independent replay
        // of the swapped trace itself reaches the claim.
        for i in 0..t.len().saturating_sub(1) {
            let mut m = t.clone();
            m.swap(i, i + 1);
            if m != *t && check(&s, h, &m, sp.term).is_ok() {
                tolerated[1] += 1;
                assert_eq!(
                    crate::jit::specialise::replay(&s, h, &m).map(|(_, r)| r),
                    Some(sp.term),
                    "{name}: swap {i} was accepted by check, but an independent replay of the swapped trace does not confirm it reaches the claim"
                );
            }
            counts[1] += 1;
        }
        // 3. Retarget a step to another subterm of the source. A
        // retargeted step could in principle hit a different valid
        // redex and still reach the same claim (observed on the
        // corpus: over_application_pap_producing_root), so acceptance
        // is allowed, but only if an independent replay of the
        // retargeted trace itself reaches the claim.
        let subs = subterms(&s, h);
        for i in 0..t.len() {
            let Step { kind: Kind::BetaV | Kind::Dist | Kind::Fold, redex } = t[i] else { continue };
            for &other in subs.iter().filter(|&&u| u != redex).take(8) {
                let mut m = t.clone();
                m[i] = Step { redex: other, ..t[i] };
                if check(&s, h, &m, sp.term).is_ok() {
                    tolerated[2] += 1;
                    assert_eq!(
                        crate::jit::specialise::replay(&s, h, &m).map(|(_, r)| r),
                        Some(sp.term),
                        "{name}: retargeting step {i} was accepted by check, but an independent replay of the retargeted trace does not confirm it reaches the claim"
                    );
                }
                counts[2] += 1;
            }
        }
        // 4. Change one leaf of the claim.
        let mut scratch = TermStore::new();
        let claim = copy(&sp.store, &mut scratch, sp.term, &mut HashMap::new());
        if let Some(bad) = bump_one_leaf(&mut scratch, claim) {
            assert!(check(&s, h, t, bad).is_err(), "{name}: a changed claim was accepted");
            counts[3] += 1;
        }
        // 5. Truncate the trace.
        for len in 0..t.len() {
            assert!(check(&s, h, &t[..len], sp.term).is_err(), "{name}: truncation to {len} was accepted");
            counts[4] += 1;
        }
        // 6. Change a βv spine: an argument dropped, two neighbours swapped, an operator argument put under a `div`.
        // The mutant redex is built in a store of its own: `check` looks a redex up before it reads it.
        for i in 0..t.len() {
            let Step { kind: Kind::BetaV, redex } = t[i] else { continue };
            let mut scratch = TermStore::new();
            let redex = copy(&sp.store, &mut scratch, redex, &mut HashMap::new());
            let (mut head, mut args) = (redex, Vec::new());
            while let &Term::App(f, a) = scratch.resolve(head) {
                args.push(a);
                head = f;
            }
            args.reverse();
            let mut spines: Vec<Vec<Hash>> = Vec::new();
            for j in 0..args.len() {
                if args.len() > 1 {
                    spines.push(args.iter().enumerate().filter(|&(k, _)| k != j).map(|(_, &a)| a).collect());
                }
                if j + 1 < args.len() {
                    let mut swapped = args.clone();
                    swapped.swap(j, j + 1);
                    spines.push(swapped);
                }
                if matches!(scratch.resolve(args[j]), Term::Prim(..)) {
                    let mut partial = args.clone();
                    partial[j] = scratch.prim(op("div"), args[j], args[j]);
                    spines.push(partial);
                    partial_spines += 1;
                }
            }
            for spine in spines {
                let mutant = spine.iter().fold(head, |f, &a| scratch.app(f, a));
                if mutant == redex {
                    continue;
                }
                let mut m = t.clone();
                m[i] = Step { redex: mutant, ..t[i] };
                if check(&s, h, &m, sp.term).is_ok() {
                    tolerated[5] += 1;
                    assert_eq!(
                        crate::jit::specialise::replay(&s, h, &m).map(|(_, r)| r),
                        Some(sp.term),
                        "{name}: a changed spine at step {i} was accepted by check, but an independent replay does not confirm it reaches the claim"
                    );
                }
                counts[5] += 1;
            }
        }
    }
    eprintln!("mutation counts: {counts:?}, tolerated: {tolerated:?}");
    assert!(counts.iter().all(|&c| c > 0), "every mutation kind must run at least once: {counts:?}");
    assert!(partial_spines > 0, "no corpus trace holds a step with an operator argument");
}

fn one_eta(s: &TermStore, h: Hash, redex: Hash, claimed: Hash) -> Result<(), CheckError> {
    check(s, h, &[Step { kind: Kind::Eta, redex }], claimed)
}

/// `rec f n acc = if n <= 0 then acc else f (n - 1) (n * acc)`, with `extra` added to the base case's `acc` when given
/// (a `Var` index the caller picks, so a test can point it outside the rec).
fn r2_with(s: &mut TermStore, extra: Option<u32>) -> Hash {
    let (f, n, acc, zero, one) = (s.var(2), s.var(1), s.var(0), s.lit(0), s.lit(1));
    let c = s.prim(op("le"), n, zero);
    let base = match extra {
        Some(i) => {
            let v = s.var(i);
            s.prim(op("add"), acc, v)
        }
        None => acc,
    };
    let n1 = s.prim(op("sub"), n, one);
    let na = s.prim(op("mul"), n, acc);
    let call = s.app2(f, n1, na);
    let body = s.if_(c, base, call);
    let inner = s.abs(body);
    let inner = s.abs(inner);
    s.rec(inner)
}

/// `\x1 .. xn. head x1 .. xn`, the arguments in the order given (each a `Var` index under the n binders).
fn lam_apps(s: &mut TermStore, n: usize, head: Hash, args: &[Hash]) -> Hash {
    let mut t = head;
    for &a in args {
        t = s.app(t, a);
    }
    for _ in 0..n {
        t = s.abs(t);
    }
    t
}

#[test]
fn accepts_an_eta_step_on_its_exact_shape() {
    // (\h. h 1 2) (\x y. R2 x y)  ->  (\h. h 1 2) R2
    let mut s = TermStore::new();
    let r2 = r2_with(&mut s, None);
    let (v0, v1, one, two) = (s.var(0), s.var(1), s.lit(1), s.lit(2));
    let redex = lam_apps(&mut s, 2, r2, &[v1, v0]);
    let call = s.app2(v0, one, two);
    let user = s.abs(call);
    let h = s.app(user, redex);
    let want = s.app(user, r2);
    assert_eq!(one_eta(&s, h, redex, want), Ok(()));
}

#[test]
fn rejects_an_eta_step_off_its_shape() {
    let mut s = TermStore::new();
    let r2 = r2_with(&mut s, None);
    let (v0, v1, v2, one) = (s.var(0), s.var(1), s.var(2), s.lit(1));
    let reason = |s: &TermStore, redex: Hash, claimed: Hash| one_eta(s, redex, redex, claimed).unwrap_err().reason;
    // A redex that does not occur: the step names a term the source lacks.
    let good = lam_apps(&mut s, 2, r2, &[v1, v0]);
    let err = one_eta(&s, r2, good, r2).unwrap_err();
    assert_eq!((err.step, err.reason), (0, "redex does not occur in the current term"));
    // n = 0: the redex is the rec itself.
    assert_eq!(reason(&s, r2, r2), "eta redex has no binders");
    // Fewer applications than binders: \x y. R2 y.
    let short = lam_apps(&mut s, 2, r2, &[v0]);
    assert_eq!(reason(&s, short, short), "eta redex body is not n applications");
    // Arguments out of order: \x y. R2 y x.
    let swapped = lam_apps(&mut s, 2, r2, &[v0, v1]);
    assert_eq!(reason(&s, swapped, r2), "eta arguments are not the binders in order");
    // An argument that is not a binder: \x y. R2 x 1.
    let lit = lam_apps(&mut s, 2, r2, &[v1, one]);
    assert_eq!(reason(&s, lit, r2), "eta arguments are not the binders in order");
    // A lambda head is never expanded: \x y. (\a b. a) x y.
    let k = {
        let a = s.var(1);
        let b = s.abs(a);
        s.abs(b)
    };
    let abs_head = lam_apps(&mut s, 2, k, &[v1, v0]);
    assert_eq!(reason(&s, abs_head, k), "eta head is not a literal rec");
    // Nor is a variable (it may hold an Int): \h x y. h x y.
    let h_xy = lam_apps(&mut s, 2, v2, &[v1, v0]);
    let var_head = s.abs(h_xy);
    let err = one_eta(&s, var_head, h_xy, r2).unwrap_err();
    assert_eq!(err.reason, "eta head is not a literal rec");
    // A rec of another arity than the binder count: R3 under two, R2 under three.
    let r3 = {
        let (c, d, b, g) = (s.var(0), s.var(1), s.var(2), s.var(3));
        let zero = s.lit(0);
        let cond = s.prim(op("le"), b, zero);
        let base = s.prim(op("add"), c, d);
        let b1 = s.prim(op("sub"), b, one);
        let c1 = s.prim(op("add"), c, one);
        let call = s.app(g, b1);
        let call = s.app2(call, c1, d);
        let body = s.if_(cond, base, call);
        let i1 = s.abs(body);
        let i2 = s.abs(i1);
        let i3 = s.abs(i2);
        s.rec(i3)
    };
    let wide = lam_apps(&mut s, 2, r3, &[v1, v0]);
    assert_eq!(reason(&s, wide, r2), "rec arity differs from the binder count");
    let narrow = lam_apps(&mut s, 3, r2, &[v2, v1, v0]);
    assert_eq!(reason(&s, narrow, r3), "rec arity differs from the binder count");
    // The rec mentions an outer binder: \x y. (rec f n acc = if n <= 0 then acc + x else ...) x y. Under the rec's
    // three binders, x is Var(4).
    let uses_x = r2_with(&mut s, Some(4));
    let xi = lam_apps(&mut s, 2, uses_x, &[v1, v0]);
    assert_eq!(reason(&s, xi, uses_x), "rec mentions an eta binder");
    // A control: the exact shape is accepted.
    assert_eq!(one_eta(&s, good, good, r2), Ok(()));
}

#[test]
fn an_eta_step_over_a_shared_doubling_chain_is_prompt() {
    // rec f a b = t_40, t_0 = a + b, t_{i+1} = t_i + t_i: 2^40 paths, 41 nodes.
    let mut s = TermStore::new();
    let (a, b) = (s.var(1), s.var(0));
    let mut t = s.prim(op("add"), a, b);
    for _ in 0..40 {
        t = s.prim(op("add"), t, t);
    }
    let inner = s.abs(t);
    let inner = s.abs(inner);
    let r = s.rec(inner);
    let (v0, v1) = (s.var(0), s.var(1));
    let redex = lam_apps(&mut s, 2, r, &[v1, v0]);
    assert_eq!(one_eta(&s, redex, redex, r), Ok(()));
}

fn one_dist(s: &TermStore, h: Hash, redex: Hash, claimed: Hash) -> Result<(), CheckError> {
    check(s, h, &[Step { kind: Kind::Dist, redex }], claimed)
}

/// `(if c t e) a` and its distributed form `if c (t a) (e a)`, built in `s`.
fn dist_pair(s: &mut TermStore, c: Hash, t: Hash, e: Hash, a: Hash) -> (Hash, Hash) {
    let head = s.if_(c, t, e);
    let (ta, ea) = (s.app(t, a), s.app(e, a));
    (s.app(head, a), s.if_(c, ta, ea))
}

#[test]
fn accepts_a_dist_step_on_its_exact_shape() {
    let mut s = TermStore::new();
    let (v0, one, two, three, zero) = (s.var(0), s.lit(1), s.lit(2), s.lit(3), s.lit(0));
    let id = s.abs(v0);
    let inc_body = s.prim(op("add"), v0, one);
    let inc = s.abs(inc_body);
    // a value argument, a call, and a division that fails: the argument is never required to be a value
    let call = s.app(id, three);
    let div = s.prim(op("div"), one, zero);
    for a in [two, call, div] {
        let (redex, want) = dist_pair(&mut s, one, id, inc, a);
        assert_eq!(one_dist(&s, redex, redex, want), Ok(()));
    }
    // under a binder: \w. (if w id inc) w  ->  \w. if w (id w) (inc w)
    let (redex, want) = dist_pair(&mut s, v0, id, inc, v0);
    let (h, claimed) = (s.abs(redex), s.abs(want));
    assert_eq!(one_dist(&s, h, redex, claimed), Ok(()));
    // two occurrences, one step: R + R  ->  D + D
    let (redex, want) = dist_pair(&mut s, one, id, inc, two);
    let (h, claimed) = (s.prim(op("add"), redex, redex), s.prim(op("add"), want, want));
    assert_eq!(one_dist(&s, h, redex, claimed), Ok(()));
}

#[test]
fn rejects_a_dist_step_off_its_shape() {
    let mut s = TermStore::new();
    let (v0, one, two) = (s.var(0), s.lit(1), s.lit(2));
    let id = s.abs(v0);
    let inc_body = s.prim(op("add"), v0, one);
    let inc = s.abs(inc_body);
    let reason = |r: Result<(), CheckError>| r.unwrap_err().reason;
    // not an application
    let iff = s.if_(one, id, inc);
    assert_eq!(reason(one_dist(&s, iff, iff, iff)), "redex is not an application");
    // a head that is an Abs, a Var (under a binder) or a Prim
    let abs_head = s.app(id, two);
    assert_eq!(reason(one_dist(&s, abs_head, abs_head, two)), "redex head is not an if");
    let var_call = s.app(v0, two);
    let var_head = s.abs(var_call);
    assert_eq!(reason(one_dist(&s, var_head, var_call, var_head)), "redex head is not an if");
    let sum = s.prim(op("add"), one, two);
    let prim_head = s.app(sum, two);
    assert_eq!(reason(one_dist(&s, prim_head, prim_head, prim_head)), "redex head is not an if");
    // a redex that does not occur
    let (redex, want) = dist_pair(&mut s, one, id, inc, two);
    assert_eq!(reason(one_dist(&s, two, redex, want)), "redex does not occur in the current term");
    // a correct replay whose claim has the arms swapped, the argument missing from one arm, or the argument applied
    // to the condition
    let (ia, ea) = (s.app(id, two), s.app(inc, two));
    let swapped = s.if_(one, ea, ia);
    let missing = s.if_(one, ia, inc);
    let cond = s.app(one, two);
    let on_cond = s.if_(cond, ia, ea);
    for bad in [swapped, missing, on_cond] {
        assert_eq!(reason(one_dist(&s, redex, redex, bad)), "replay does not end at the claimed term");
    }
}

fn one_fold(s: &TermStore, h: Hash, redex: Hash, claimed: Hash) -> Result<(), CheckError> {
    check(s, h, &[Step { kind: Kind::Fold, redex }], claimed)
}

#[test]
fn accepts_a_fold_step_on_its_exact_shape() {
    let mut s = TermStore::new();
    // each operator on two literals, to its value
    for (op, x, y, v) in [(op("add"), 7, 2, 9), (op("sub"), 2, 7, -5), (op("mul"), -3, 4, -12), (op("div"), -7, 2, -3),
                          (op("mod"), -7, 2, -1), (op("lt"), 2, 7, 1), (op("le"), 7, 7, 1), (op("eq"), 7, 2, 0)] {
        let (a, b) = (s.lit(x), s.lit(y));
        let (redex, want) = (s.prim(op, a, b), s.lit(v));
        assert_eq!(one_fold(&s, redex, redex, want), Ok(()), "{op:?}");
    }
    // an if on a nonzero literal (7, -1) takes its then-arm, on zero its else-arm; the arms need not be values
    let (v0, zero, one, seven, minus) = (s.var(0), s.lit(0), s.lit(1), s.lit(7), s.lit(-1));
    let id = s.abs(v0);
    let div = s.prim(op("div"), one, zero);
    for (k, want) in [(seven, id), (minus, id), (zero, div)] {
        let iff = s.if_(k, id, div);
        assert_eq!(one_fold(&s, iff, iff, want), Ok(()));
    }
    // under a binder: \w. w + 3 * 4  ->  \w. w + 12
    let (three, four, twelve) = (s.lit(3), s.lit(4), s.lit(12));
    let redex = s.prim(op("mul"), three, four);
    let (body, folded) = (s.prim(op("add"), v0, redex), s.prim(op("add"), v0, twelve));
    let (h, claimed) = (s.abs(body), s.abs(folded));
    assert_eq!(one_fold(&s, h, redex, claimed), Ok(()));
    // two occurrences, one step: (3 * 4) - (3 * 4)  ->  12 - 12
    let (h, claimed) = (s.prim(op("sub"), redex, redex), s.prim(op("sub"), twelve, twelve));
    assert_eq!(one_fold(&s, h, redex, claimed), Ok(()));
}

#[test]
fn rejects_a_fold_step_off_its_shape() {
    let mut s = TermStore::new();
    let (v0, zero, one, two, minus, min) = (s.var(0), s.lit(0), s.lit(1), s.lit(2), s.lit(-1), s.lit(i64::MIN));
    let reason = |r: Result<(), CheckError>| r.unwrap_err().reason;
    // outside the operator's domain
    for (op, a, b) in [(op("div"), one, zero), (op("mod"), one, zero), (op("div"), min, minus)] {
        let redex = s.prim(op, a, b);
        assert_eq!(reason(one_fold(&s, redex, redex, one)), "the operator has no value on these literals", "{op:?}");
    }
    // an operand that is a variable (under a binder), or an operator node that would itself fold
    let var_op = s.prim(op("add"), v0, one);
    let h = s.abs(var_op);
    assert_eq!(reason(one_fold(&s, h, var_op, h)), "fold operands are not literals");
    let inner = s.prim(op("add"), one, two);
    let nested = s.prim(op("add"), inner, two);
    assert_eq!(reason(one_fold(&s, nested, nested, nested)), "fold operands are not literals");
    // a condition that is a variable, or an operator node that would itself fold
    let var_if = s.if_(v0, one, two);
    let h = s.abs(var_if);
    assert_eq!(reason(one_fold(&s, h, var_if, h)), "fold condition is not a literal");
    let cond = s.prim(op("lt"), zero, one);
    let op_if = s.if_(cond, one, two);
    assert_eq!(reason(one_fold(&s, op_if, op_if, one)), "fold condition is not a literal");
    // an application
    let id = s.abs(v0);
    let app = s.app(id, one);
    assert_eq!(reason(one_fold(&s, app, app, one)), "redex is not an operator or an if");
    // a redex that does not occur
    assert_eq!(reason(one_fold(&s, two, inner, two)), "redex does not occur in the current term");
    // a correct replay to the other arm
    let lit_if = s.if_(one, one, two);
    assert_eq!(reason(one_fold(&s, lit_if, lit_if, two)), "replay does not end at the claimed term");
}

/// `(lam (w1 .. wn) (SRC w1 .. wn))` read from text: the call closed over its arguments, as the spec writes it.
fn written_applied(s: &mut TermStore, src: &str, n: usize) -> Hash {
    let ws: Vec<String> = (1..=n).map(|i| format!("w{i}")).collect();
    let ws = ws.join(" ");
    crate::lang::syntax::parse(s, &format!("(lam ({ws}) ({src} {ws}))")).unwrap()
}

#[test]
fn applied_is_the_call_closed_over_its_arguments() {
    use crate::lang::eval::apply_term;
    use crate::lang::syntax::parse;
    // (source, count): a chain at its count and called short, an entry answering a function, a root `Rec`, a division.
    let cases = [
        ("(lam (x y) (add x y))", 2),
        ("(lam (x y) (add x y))", 1),
        ("(lam (x) (let (g (lam (y) (add x y))) g))", 2),
        ("(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))", 1),
        ("(lam (x y) (div x y))", 2),
    ];
    let vectors: [[i64; 3]; 3] = [[0, 0, 0], [5, 2, -3], [7, 0, 1]];
    for (src, n) in cases {
        let mut s = TermStore::new();
        let h = parse(&mut s, src).unwrap();
        let (a_store, a) = applied(&s, h, n).unwrap_or_else(|| panic!("{src} at {n}: closed, so it has an applied term"));
        let mut w = TermStore::new();
        let want = written_applied(&mut w, src, n);
        assert_eq!(a, want, "{src} at {n}: the applied term is the written one");
        for v in vectors {
            let args = &v[..n];
            assert_eq!(apply_term(&a_store, a, args), apply_term(&s, h, args), "{src} at {n} on {args:?}");
        }
    }
    // The division's errors are among the compared answers: the zero divisor is an error on both sides.
    let mut s = TermStore::new();
    let h = parse(&mut s, "(lam (x y) (div x y))").unwrap();
    let (a_store, a) = applied(&s, h, 2).unwrap();
    assert!(apply_term(&a_store, a, &[7, 0]).is_err());
}

#[test]
fn applied_at_zero_is_the_term_and_an_open_term_has_none() {
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, "(lam (x) (add x 1))").unwrap();
    let (_, a) = applied(&s, h, 0).unwrap();
    assert_eq!(a, h);
    // `\. Var 1` has a free variable: no binder count closes it.
    let v1 = s.var(1);
    let open = s.abs(v1);
    for n in 0..=2 {
        assert!(applied(&s, open, n).is_none(), "open term at {n}");
    }
}

/// The first application spine of `t`, outermost first, whose head is a lambda and which has an argument that is not a
/// value; failing that, the first whose head is a lambda.
fn spine_redex(s: &TermStore, t: Hash) -> Hash {
    fn go(s: &TermStore, t: Hash, compound: bool, in_head: bool) -> Option<Hash> {
        let term = s.resolve(t);
        if let (&Term::App(..), false) = (term, in_head) {
            let (mut head, mut args) = (t, Vec::new());
            while let &Term::App(f, a) = s.resolve(head) {
                args.push(a);
                head = f;
            }
            if matches!(s.resolve(head), Term::Abs(_)) && (!compound || args.iter().any(|&a| !is_value(s, a))) {
                return Some(t);
            }
        }
        match *term {
            Term::App(f, a) => go(s, f, compound, true).or_else(|| go(s, a, compound, false)),
            _ => children(term).into_iter().find_map(|c| go(s, c, compound, false)),
        }
    }
    go(s, t, true, false).or_else(|| go(s, t, false, false)).expect("the row has a spine headed by a lambda")
}

/// `h` applied to each tuple of a literal and a closure, as many as `h` has leading binders: its answers with a
/// closure bound where a variable may sit under an operator.
fn answers(s: &mut TermStore, h: Hash) -> Vec<Result<i64, crate::lang::eval::EvalError>> {
    let mut n = 0;
    let mut t = h;
    while let &Term::Abs(b) = s.resolve(t) {
        n += 1;
        t = b;
    }
    let (three, v0) = (s.lit(3), s.var(0));
    let id = s.abs(v0);
    (0..1u32 << n)
        .map(|bits| {
            let call = (0..n).fold(h, |f, i| s.app(f, if bits >> i & 1 == 1 { id } else { three }));
            crate::lang::eval::apply_term(s, call, &[])
        })
        .collect()
}

#[test]
fn spine_steps() {
    use crate::support::samples::source;
    // A spine step and the term it leaves.
    let accepted = [
        // one value argument, and two in one step
        ("(lam (x) ((lam (t) (add t 1)) x))", "(lam (x) (add x 1))"),
        ("(lam (x y) ((lam (a b) (sub a b)) x y))", "(lam (x y) (sub x y))"),
        // an operator tree whose parameter is evaluated first
        ("(lam (x y) ((lam (t) (add t 1)) (add x y)))", "(lam (x y) (add (add x y) 1))"),
        // between two values; the tree moves past the value after it
        ("(lam (x y) ((lam (a t b) (add (sub a t) b)) x (add x y) y))", "(lam (x y) (add (sub x (add x y)) y))"),
        // first used by an `if`'s condition
        ("(lam (x) ((lam (t) (if t 1 2)) (add x 1)))", "(lam (x) (if (add x 1) 1 2))"),
        // used twice, the first use reached
        ("(lam (x) ((lam (t) (add t t)) (add x 1)))", "(lam (x) (add (add x 1) (add x 1)))"),
        // after an operand that is itself a tree
        ("(lam (x y) ((lam (t) (add (and x y) t)) (add x 1)))", "(lam (x y) (add (and x y) (add x 1)))"),
        // a call's head a lambda that holds the parameter: the argument is reached first
        ("(lam (x) ((lam (t) ((lam (y) t) t)) (add x 1)))", "(lam (x) ((lam (y) (add x 1)) (add x 1)))"),
        // two trees whose parameters are used in the other order: each is reached first, past the other
        ("(lam (x y) ((lam (a b) (sub b a)) (add x 1) (add y 1)))", "(lam (x y) (sub (add y 1) (add x 1)))"),
        // a call's head a tree: `NotAFunction` comes after the argument
        ("(lam (x) ((lam (t) ((add x 2) t)) (add x 1)))", "(lam (x) ((add x 2) (add x 1)))"),
    ];
    for (src, want) in accepted {
        let mut s = TermStore::new();
        let (h, want) = (source(&mut s, src), source(&mut s, want));
        let redex = spine_redex(&s, h);
        assert_eq!(one_step(&s, h, redex, want), Ok(()), "{src}");
        assert_eq!(answers(&mut s, h), answers(&mut s, want), "{src}");
    }
    let refused = [
        // first used inside an arm
        "(lam (x) ((lam (t) (if x t 0)) (add x 1)))",
        // unused, a closure under the operator: dropping it would drop a `TypeError`
        "((lam (f) ((lam (t) 0) (add f 1))) (lam (y) y))",
        // a partial operator in the argument
        "(lam (x y) ((lam (t) (add t 1)) (div x y)))",
        "(lam (x y) ((lam (t) (add t 1)) (add 1 (mod x y))))",
        // fewer arguments than binders: the parameter is under the binder left
        "(lam (x) ((lam (t u) (add t u)) (add x 1)))",
        // first used under a lambda that is not applied
        "(lam (x) ((lam (t) (lam (y) t)) (add x 1)))",
        // first used after a call
        "(lam (x) ((lam (g) ((lam (t) (add (g x) t)) (add x 1))) (lam (y) y)))",
        // first used after a division
        "(lam (x y) ((lam (t) (add (div x y) t)) (add x 1)))",
        // an argument that is an `if`, and one that is a call
        "(lam (x) ((lam (t) (add t 1)) (if x 1 2)))",
        "(lam (x) ((lam (t) (add t 1)) ((lam (y) y) x)))",
    ];
    for src in refused {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let redex = spine_redex(&s, h);
        let err = one_step(&s, h, redex, h).unwrap_err();
        assert_eq!((err.step, err.reason), (0, "redex argument is not a value"), "{src}");
    }
    let mut s = TermStore::new();
    let dropped = source(&mut s, "((lam (f) ((lam (t) 0) (add f 1))) (lam (y) y))");
    assert_eq!(crate::lang::eval::apply_term(&s, dropped, &[]), Err(crate::lang::eval::EvalError::TypeError));
    // More arguments than the head has binders.
    let h = source(&mut s, "(lam (x) ((lam (t) t) x x))");
    let redex = spine_redex(&s, h);
    assert_eq!(one_step(&s, h, redex, h).unwrap_err().reason, "redex head is not a lambda");
}
