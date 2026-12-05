//! The loop form's machine parts: `local.set` (the `Set` class) writes one parameter slot of the frame, and `Br`
//! restarts the function on the current frame.
use super::tests::{konst, row, take_mem};
use super::*;

/// The test's `MeaningEnv` at the answer type `r` with the guard's else answer `z`: the real `choose_fn`, the
/// environment of no functions (a call answers 0 at the memory it was given), `restart` as given and `named` the tables
/// the program's `CallIndirect`s may name (`machine::named_tables`; the tests of other forms name none).
fn meaning_env<'a>(c: &mut Cx, w: &Machine, r: At, ms: MemMarks, z: At, restart: At, named: &'a [(usize, &'a Dispatch)]) -> MeaningEnv<'a> {
    let n = w.n;
    let none = c.lam(w.v(), |c, _j| {
        c.lam(w.fr(), |c, _fr| {
            let mem = w.mem(c, ms.mem);
            c.lam(mem, |c, mu| {
                let ret = arrow(w.v(), arrow(w.mem(c, ms.mem), c.at(r)));
                c.lam(ret, |c, k| app2(c.at(k), lit(n, 0), c.at(mu)))
            })
        })
    });
    let none = c.mark(none);
    let ch = c.mark(choose_fn());
    MeaningEnv { r, mem: ms, ch, z, calls: none, restart, named, direct: &[] }
}

/// A `restart` for tests whose code holds no `Br`, or whose `Br` is not taken: `\fr mu. kk fr (0, s) mu` (`R` is
/// abstract, so no closed term fits).
fn restart_via(c: &mut Cx, w: &Machine, mem: At, s_ty: At, kk: At, s: At) -> At {
    let n = w.n;
    let restart = c.lam(w.fr(), |c, fr2| {
        let mem_ty = w.mem(c, mem);
        c.lam(mem_ty, |c, mu2| app3(c.at(kk), c.at(fr2), mkpair(c.at(s_ty), lit(n, 0), c.at(s)), c.at(mu2)))
    });
    c.mark(restart)
}

fn get(i: i64) -> Ins {
    Ins::Row { name: "local.get", operand: i }
}
fn set(i: i64) -> Ins {
    Ins::Row { name: "local.set", operand: i }
}

/// The width-3 frame `(s[0], (s[1], (s[2], s[3])))` of bound variables: a clobbered slot or terminal word shows, where
/// `Machine::frame`'s literal zeros would hide it. `word(i)` overrides slot `i`.
fn var_frame(c: &Cx, w: &Machine, s: [At; 4], word: &dyn Fn(usize) -> Option<Expr>) -> Expr {
    (0..3).rev().fold(c.at(s[3]), |acc, i| mkpair(w.words(2 - i, w.v()), word(i).unwrap_or_else(|| c.at(s[i])), acc))
}

/// Over a hand-built frame of variables, `[get 1, konst 1, add, Set i, get j]` hands the continuation the frame with
/// slot `i` replaced by `a1 + 1`, and pushes that word when `i == j` and slot `j`'s variable otherwise. Reading the old
/// slot after a write is rejected.
#[test]
fn local_set_writes_one_slot() {
    let t = crate::wasm::table();
    let w = Machine { n: 8, fw: 3, table: t };
    let n = w.n;
    // S R Mem al nx ld st k a0 a1 a2 z s mu Z (read through `take_mem` as S R k a0 a1 a2 z s mu Z)
    let law_for = |i: usize, j: usize, read_old: bool| {
        let mut tys: Vec<Ty> = vec![
            ty!(|_c, _x| sort(2)),
            ty!(|_c, _x| sort(0)),
            ty!(|c, x| { let t = w.sty(c, &[K::W], x[0]); w.g(c, x[1], x[2], t) }),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|c, x| c.at(x[0])),
            ty!(|c, x| w.mem(c, x[2])),
            ty!(|c, x| c.at(x[1])),
        ];
        tys.splice(2..2, statement::mem_tys(w, 2));
        let code = [get(1), konst(1), row("add"), set(i as i64), get(j as i64)];
        law(&tys, move |c, x| {
            let (ms, x) = take_mem(x, 2);
            let p = w.prog(c, &code, &[], x[0], &[], &[]);
            let p = c.mark(p);
            let restart = restart_via(c, &w, ms.mem, x[0], x[2], x[7]);
            let me = meaning_env(c, &w, x[1], ms, x[9], restart, &[]);
            let slots = [x[3], x[4], x[5], x[6]];
            let fr = var_frame(c, &w, slots, &|_| None);
            let l = app3(w.meaning(c, p, x[2], &me), fr, c.at(x[7]), c.at(x[8]));
            let written = app2(add(n), c.at(x[4]), lit(n, 1));
            let fr2 = var_frame(c, &w, slots, &|s| (s == i).then(|| written.clone()));
            let top = if i == j && !read_old { written.clone() } else { c.at(slots[j]) };
            (refl(l), id(c.at(x[1]), l, app3(c.at(x[2]), fr2, mkpair(c.at(x[0]), top, c.at(x[7])), c.at(x[8]))))
        })
    };
    tatic_kernel::scoped(|| {
        for i in 0..3 {
            for j in 0..3 {
                let (p, s) = law_for(i, j, false);
                ck(&format!("set {i}, get {j}"), &p, &s);
            }
            let (p, s) = law_for(i, i, true);
            assert!(holds(&p, &s).is_err(), "set {i}, get {i} must not read the old slot");
        }
    });
}

/// With a stub `restart` (a bound variable), each list is `[word]` and means `restart fr' mu`: the stack under the `Br`
/// and the code after it are ignored, and `fr'` is the frame at the `Br`, the terminal word included. Restarting on the
/// frame before the write is rejected.
#[test]
fn br_restarts_on_the_current_frame() {
    let t = crate::wasm::table();
    let w = Machine { n: 8, fw: 3, table: t };
    let n = w.n;
    let cases: [(&str, Vec<Ins>, bool); 4] = [
        ("[konst 1, Set 0, konst 9, Br, add]", vec![konst(1), set(0), konst(9), Ins::Br, row("add")], true),
        ("[Br, get 0, add]", vec![Ins::Br, get(0), row("add")], false),
        ("[konst 1, Br, add]", vec![konst(1), Ins::Br, row("add")], false),
        ("[Br]", vec![Ins::Br], false),
    ];
    // S R Mem al nx ld st k restart a0 a1 a2 z s mu Z (read through `take_mem`)
    let law_for = |code: &[Ins], writes: bool, old_frame: bool| {
        assert_eq!(out_stack(&t, code, vec![], &[], &[]), vec![K::W], "the list is [word]");
        let mut tys: Vec<Ty> = vec![
            ty!(|_c, _x| sort(2)),
            ty!(|_c, _x| sort(0)),
            ty!(|c, x| { let t = w.sty(c, &[K::W], x[0]); w.g(c, x[1], x[2], t) }),
            ty!(|c, x| { let m = w.mem(c, x[2]); arrow(w.fr(), arrow(m, c.at(x[1]))) }),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|_c, _x| bv_ty(n)),
            ty!(|c, x| c.at(x[0])),
            ty!(|c, x| w.mem(c, x[2])),
            ty!(|c, x| c.at(x[1])),
        ];
        tys.splice(2..2, statement::mem_tys(w, 2));
        let code = code.to_vec();
        law(&tys, move |c, x| {
            let (ms, x) = take_mem(x, 2);
            let p = w.prog(c, &code, &[], x[0], &[], &[]);
            let p = c.mark(p);
            let me = meaning_env(c, &w, x[1], ms, x[10], x[3], &[]);
            let slots = [x[4], x[5], x[6], x[7]];
            let fr = var_frame(c, &w, slots, &|_| None);
            let l = app3(w.meaning(c, p, x[2], &me), fr, c.at(x[8]), c.at(x[9]));
            let fr2 = var_frame(c, &w, slots, &|s| (writes && !old_frame && s == 0).then(|| lit(n, 1)));
            (refl(l), id(c.at(x[1]), l, app2(c.at(x[3]), fr2, c.at(x[9]))))
        })
    };
    tatic_kernel::scoped(|| {
        for (name, code, writes) in &cases {
            let (p, s) = law_for(code, *writes, false);
            ck(name, &p, &s);
        }
        let (name, code, _) = &cases[0];
        let (p, s) = law_for(code, true, true);
        assert!(holds(&p, &s).is_err(), "{name} must not restart on the frame before the write");
    });
}

/// `[konst 0, konst 1, lt, If([konst 5, Set 0, konst 1], [Br]), get 0, add]` at arity 1 is `[word]` and, with
/// `p0 = 2`, means the word 6: the condition holds, and the then arm's write is what `get 0` reads after the join.
#[test]
fn a_frame_write_flows_across_the_join() {
    let t = crate::wasm::table();
    let w = Machine { n: 8, fw: 1, table: t };
    let n = w.n;
    let code = vec![
        konst(0),
        konst(1),
        row("lt"),
        Ins::If(vec![konst(5), set(0), konst(1)], vec![Ins::Br]),
        get(0),
        row("add"),
    ];
    assert_eq!(out_stack(&t, &code, vec![], &[], &[]), vec![K::W]);
    assert!(shape_check(&t, &[Some(&Entry { width: 1, env: EnvAccess::Direct, code: code.clone() })], &[]).is_ok());
    // S R Mem al nx ld st k s mu Z (read through `take_mem`)
    let law_for = |answer: u128| {
        let mut tys: Vec<Ty> = vec![
            ty!(|_c, _x| sort(2)),
            ty!(|_c, _x| sort(0)),
            ty!(|c, x| { let t = w.sty(c, &[K::W], x[0]); w.g(c, x[1], x[2], t) }),
            ty!(|c, x| c.at(x[0])),
            ty!(|c, x| w.mem(c, x[2])),
            ty!(|c, x| c.at(x[1])),
        ];
        tys.splice(2..2, statement::mem_tys(w, 2));
        let code = code.clone();
        law(&tys, move |c, x| {
            let (ms, x) = take_mem(x, 2);
            let p = w.prog(c, &code, &[], x[0], &[], &[]);
            let p = c.mark(p);
            let restart = restart_via(c, &w, ms.mem, x[0], x[2], x[3]);
            let me = meaning_env(c, &w, x[1], ms, x[5], restart, &[]);
            let l = app3(w.meaning(c, p, x[2], &me), w.frame(&[lit(n, 2)]), c.at(x[3]), c.at(x[4]));
            let want = app3(c.at(x[2]), w.frame(&[lit(n, 5)]), mkpair(c.at(x[0]), lit(n, answer), c.at(x[3])), c.at(x[4]));
            (refl(l), id(c.at(x[1]), l, want))
        })
    };
    tatic_kernel::scoped(|| {
        let (p, s) = law_for(6);
        ck("the write flows across the join: 1 + 5", &p, &s);
        let (p, s) = law_for(3);
        assert!(holds(&p, &s).is_err(), "1 + 2 (the frame before the write) must be rejected");
    });
}

/// p1 (spec D1a, step 3): the `call_indirect` arm folds `(op == t) chain_t` over the tables its piece names, and at an
/// operand `lit(n, t)` of `CallIndirect(t)` that is the arm over every table of the module: a test against another table's
/// literal reduces to false. The program `[konst 0, konst 7, konst idx, CallIndirect(1)]` over three tables is `def_eq` with
/// `named` the one table 1 and with all three, at an index in table 1, one in no table and one in another table; with `named`
/// lacking table 1 the call answers `z` (step 4: the operand is not one the piece can apply, and the full arm enters a callee
/// there, so this pins the case that cannot occur).
#[test]
fn the_pruned_arm_is_the_full_arm_on_a_named_operand() {
    let t = crate::wasm::table();
    let w = Machine { n: 8, fw: 2, table: t };
    let tables = vec![
        Dispatch { width: 1, members: vec![0] },
        Dispatch { width: 2, members: vec![3, 5] },
        Dispatch { width: 1, members: vec![4] },
    ];
    // S R Mem k s mu z (read through `take_mem` as S R k s mu z)
    let tys = || -> Vec<Ty> {
        let mut tys: Vec<Ty> = vec![
            ty!(|_c, _x| sort(2)),
            ty!(|_c, _x| sort(0)),
            ty!(|c, x| { let t = w.sty(c, &[K::W], x[0]); w.g(c, x[1], x[2], t) }),
            ty!(|c, x| c.at(x[0])),
            ty!(|c, x| w.mem(c, x[2])),
            ty!(|c, x| c.at(x[1])),
        ];
        tys.splice(2..2, statement::mem_tys(w, 2));
        tys
    };
    let side = |named_ids: &[usize], idx: i64| -> Expr {
        let code = [konst(0), konst(7), konst(idx), Ins::CallIndirect(1)];
        let named: Vec<(usize, &Dispatch)> = named_ids.iter().map(|t| (*t, &tables[*t])).collect();
        tele(&mut Cx::default(), &tys(), &mut vec![], &lam, &mut |c, x| {
            let (ms, x) = take_mem(x, 2);
            let p = w.prog(c, &code, &[], x[0], &[], &tables);
            let p = c.mark(p);
            let restart = restart_via(c, &w, ms.mem, x[0], x[2], x[3]);
            let me = meaning_env(c, &w, x[1], ms, x[5], restart, &named);
            app3(w.meaning(c, p, x[2], &me), w.frame(&[]), c.at(x[3]), c.at(x[4]))
        })
    };
    let z = tele(&mut Cx::default(), &tys(), &mut vec![], &lam, &mut |c, x| c.at(take_mem(x, 2).1[5]));
    tatic_kernel::scoped(|| {
        for idx in [3, 5, 4, 9] {
            assert!(def_eq(&side(&[1], idx), &side(&[0, 1, 2], idx)), "index {idx}: the arm over table 1 is the arm over all three");
        }
        assert!(!def_eq(&side(&[1], 3), &z) && !def_eq(&side(&[1], 5), &z), "a member of table 1 enters a callee");
        assert!(def_eq(&side(&[1], 4), &z) && def_eq(&side(&[1], 9), &z), "an index outside table 1 answers z");
        assert!(def_eq(&side(&[0, 2], 3), &z), "table 1 not named: the call answers z");
        assert!(!def_eq(&side(&[0, 1, 2], 3), &z), "the full arm enters there (the case the pruned arm leaves unreachable)");
    });
}
