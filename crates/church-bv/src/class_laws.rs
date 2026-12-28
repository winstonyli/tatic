//! The class table as a source of laws, over term text (the form `parse_term` reads and `Term::show` prints), so no
//! type of this crate crosses to a caller: only text and kernel terms do. A caller (tatic's tests) asks for a term's
//! representative, then for a proof at width 64 that the two are equal, and checks that proof itself: nothing
//! returned here is trusted. Both functions panic on text `parse_term` does not read.
//!
//! The statement proved is the wasm rows' (the law gate's), which differs from this crate's at a shift alone: the
//! row's barrel shifter at the literal amount 1 yields each moved bit eta-expanded, this crate's operator passes it
//! through, and the kernel has no eta. A lemma a shift (`shift_bridge`) rewrites one spelling to the other at every
//! shift of the two sides (`spelt`), so the caller's check converts nothing across a shift. An operator term with no
//! variable is the literal of its value to the rows, and is rewritten to it the same way, by reflexivity.

use tatic_kernel::{app, app2, cong1, cong_n, id, lam, pi, refl, sort, sym, trans_proof, var, Expr};
use tatic_wasm::encoding::{apps, binders, bool0, bv_ty, constant_n, eta_bit, eta_lemma, f, good_bv, karrow, lit, low_bits};

use crate::classes::Classes;
use crate::job::{Job, Setup};
use crate::rewrite::{law_proof, ops_for, parse_term, shared_lemma, witnessed, Compiler, Node, Term, OP_INFO};

/// The width the proofs are built at.
const N: usize = 64;

/// The representative of `term`'s class, when the table knows the class and the term is not its representative.
pub fn representative(term: &str) -> Option<String> {
    Classes::get().rep(&parse_term(term)).map(|r| r.show())
}

/// `(proof, statement)` of `Pi a. GoodBv a -> Id(o a 0, row a 1)` for the shift `o` and its row's circuit: by the
/// witness's eliminator both sides are a tuple of the same bits of `a`, bare on the left and eta-expanded on the right,
/// which one `eta_lemma` a bit joins. Which bit each position reads is taken from the operator's word function.
fn shift_bridge(o: usize, row: Expr) -> (Expr, Expr) {
    let (bv, op) = (bv_ty(N), ops_for(N)[o]);
    let sides = |a: Expr| id(bv, app2(op, a, lit(N, 0)), app2(row, a, lit(N, 1)));
    let src = |i: usize| (0..N).find(|&j| (OP_INFO[o].words.w128)(1 << j, 0, low_bits(N)) == 1 << i);
    // under the eliminator's binders, `[a, g, a_0.., ga_0..]`
    let xs: Vec<Expr> = (0..N).map(|j| var((2 * N - 1 - j) as u32)).collect();
    let ys: Vec<Expr> = xs.iter().map(eta_bit).collect();
    let eta = eta_lemma().0;
    let ps = (0..N).map(|j| app2(eta, xs[j], var((N - 1 - j) as u32))).collect();
    // `\b_0 .. b_(N-1). \C k. k <the shifted bits>`
    let outs = (0..N).map(|i| src(i).map_or_else(f, |j| var((N + 1 - j) as u32))).collect();
    let word = (0..N).fold(lam(sort(1), lam(karrow(N), apps(var(0), outs))), |w, _| lam(bool0(), w));
    let joined = cong_n(&bool0(), &bv, &word, &xs, &ys, ps);
    let good = app(good_bv(N), var(0));
    (lam(bv, lam(good, app2(var(0), lam(bv, sides(var(0))), binders(N, joined)))), pi(bv, pi(good, sides(var(1)))))
}

/// `t` under the words and premises `goods`: as this crate spells it (`Compiler::ev`'s term, the one `law_proof`
/// states), as the rows do (a shift of this crate's form, its second operand 0, is its row at the literal 1; an
/// operator term with no variable is the literal of its value, which is how a caller spells a word this crate has no
/// leaf for; all else is the same term), and a proof that the first is the second. A closed term's proof is the
/// literal's reflexivity, so the kernel computes the value where that proof is used, not under what consumes it.
fn spelt(job: &mut Job, t: &Term, goods: &[(Expr, Expr)]) -> (Expr, Expr, Expr) {
    let Node::Op(o, a, b) = *t.node() else {
        let e = witnessed(job, t, N, goods).0;
        return (e, e, refl(e));
    };
    let (bv, op) = (bv_ty(N), ops_for(N)[o]);
    if t.closed() {
        let (e, r) = (t.eval(&ops_for(N), N, &[]), lit(N, t.interp(N, &[])));
        return (e, r, refl(r));
    }
    let ((ae, ar, ap), (be, br, bp)) = (spelt(job, &a, goods), spelt(job, &b, goods));
    let e = app2(op, ae, be);
    let Some(row) = OP_INFO[o].shift.filter(|_| b == Term::ZERO) else {
        let r = app2(op, ar, br);
        return (e, r, if e == r { refl(e) } else { cong_n(&bv, &bv, &op, &[ae, be], &[ar, br], vec![ap, bp]) });
    };
    let (row, one) = (constant_n(row, N), lit(N, 1));
    let bridge = shared_lemma(job, format!("row_{}{N}", OP_INFO[o].name), |_| shift_bridge(o, row)).0;
    let (mid, r) = (app2(row, ae, one), app2(row, ar, one));
    let here = app2(bridge, ae, witnessed(job, &a, N, goods).1);
    let under = || cong1(&bv, &bv, &lam(bv, app2(row, var(0), one)), ae, ar, ap);
    (e, r, if ae == ar { here } else { trans_proof(&bv, &e, &mid, &r, here, under()) })
}

/// A closed proof at width 64 that `lhs` is `rhs` for all good words, with the lemma table it cites in order, each
/// entry a statement with its proof. The statement proved is `law_proof`'s with each side as the rows spell it
/// (`spelt`): `Pi` over the `k` words (`x` outermost),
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
    let (mut proof, _) = law_proof(&mut job, N, k, &l, &r, &plan);
    let goods = Compiler::new(N, k).goods;
    let ((le, lr, lp), (re, rr, rp)) = (spelt(&mut job, &l, &goods), spelt(&mut job, &r, &goods));
    if (le, re) != (lr, rr) {
        let bv = bv_ty(N);
        // the rows' left side to ours, the law, ours to the rows' right side
        let law = apps(proof, goods.iter().map(|g| g.0).chain(goods.iter().map(|g| g.1)).collect());
        let from = trans_proof(&bv, &lr, &le, &re, sym(&bv, &le, &lr, lp), law);
        proof = trans_proof(&bv, &lr, &re, &rr, from, rp);
        proof = (0..k).fold(proof, |p, _| lam(app(good_bv(N), var(k as u32 - 1)), p));
        proof = (0..k).fold(proof, |p, _| lam(bv, p));
    }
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
    fn a_shift_is_proved_as_its_row_spells_it() {
        // The statement in the rows' spelling, built here from tatic-wasm's circuits by name. Checking the proof
        // against it converts nothing across a shift: the bound is a tenth of the cheapest such conversion measured
        // for a shift of a bare variable (1.4 M, the first law's, `docs/tier-cycle/`, "The class table step (2026-12-27)"). The gate's own tests in
        // `tatic` put the same proofs to the statement the gate builds.
        checked(|| {
            use tatic_wasm::encoding::{add, shl, shr_u, sub};
            let (bv, x, one) = (bv_ty(N), var(1), lit(N, 1));
            let (shl, shr) = (app2(shl(N), x, one), app2(shr_u(N), x, one));
            for (lhs, rhs, l, r) in [("sub(shl1(x, 0), x)", "x", app2(sub(N), shl, x), x), ("add(shr1(x, 0), 0)", "shr1(x, 0)", app2(add(N), shr, lit(N, 0)), shr)] {
                let statement = pi(bv, pi(app(good_bv(N), var(0)), id(bv, l, r)));
                let (proof, lemmas) = prove_at_64(lhs, rhs).expect("a table step");
                let mut table = Postulates::new();
                for (i, (lemma, lemma_proof)) in lemmas.into_iter().enumerate() {
                    table.prove(lemma, lemma_proof.unwrap_or_else(|| panic!("lemma {i} has no proof"))).unwrap_or_else(|e| panic!("lemma {i}: {e}"));
                }
                let before = tatic_kernel::work();
                table.check(&proof, &statement).unwrap_or_else(|e| panic!("{lhs}: the proof is not of the rows' statement: {e}"));
                let spent = tatic_kernel::work() - before;
                assert!(spent < 140_000, "{lhs}: the check converted across the shift: {spent}");
            }
        });
    }

    #[test]
    fn a_closed_term_is_spelt_as_its_literal() {
        checked(|| {
            let (goods, mut job, ones) = (Compiler::new(N, 1).goods, Job::new(Setup::empty()), low_bits(N));
            let cases = [("xor(-1, shl1(-1, 0))", 1), ("add(-1, -1)", ones - 1), ("sub(0, -1)", 1), ("lt(0, -1)", 1), ("shr1(-1, 0)", ones >> 1), ("and(-1, or(0, -1))", ones)];
            for (text, value) in cases {
                let (e, r, p) = spelt(&mut job, &parse_term(text), &goods);
                assert!(r == lit(N, value), "{text} is not spelt as {value}");
                Postulates::new().check(&p, &id(bv_ty(N), e, r)).unwrap_or_else(|why| panic!("{text}: {why}"));
            }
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
