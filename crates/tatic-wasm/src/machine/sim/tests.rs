//! The generator on straight-line, `If` and self-call bodies, over the shipped source reading (`machine::source`): the
//! tests build `Src` values by hand, so they need no term store.
use super::*;
use crate::machine::source::{cps, Src};
use crate::machine::statement::{statement, statement_in, statement_with, Clauses, SEnv, SrcFn, FIXED};
use Src::*;

/// `a op b` over the wasm table (`Src::op`; the hand-built sources of these tests use only table rows).
fn prim(op: &str, a: Box<Src<'static>>, b: Box<Src<'static>>) -> Src<'static> {
    Src::op(crate::wasm::table(), op, 0, vec![*a, *b]).unwrap()
}
/// `if a cmp b then t else f` (`Src::If` on the comparison's word).
fn iff(cmp: &str, a: Box<Src<'static>>, b: Box<Src<'static>>, t: Box<Src<'static>>, f: Box<Src<'static>>) -> Src<'static> {
    Src::If(Box::new(Src::op(crate::wasm::table(), cmp, 0, vec![*a, *b]).unwrap()), t, f)
}
/// `head args` as one closure call (`Src::apply`, not nested) whose class holds the positions `members` (width: the env
/// word and `args`).
fn app_(head: Box<Src<'static>>, args: Vec<Src<'static>>, members: Vec<usize>) -> Src<'static> {
    let class = Dispatch { width: args.len() + 1, members };
    Src::apply(crate::wasm::table(), *head, args, vec![class]).unwrap()
}

/// The table list of the width rule, for the tests: table `w` holds the `Pointer` records of width `w`, for every width
/// up to the widest record or closure call, so `CallIndirect(w)` is a closure call at width `w`.
fn by_width(records: &[Option<&Entry>]) -> Vec<Dispatch> {
    let mut widest = records.iter().flatten().map(|e| e.width).max().unwrap_or(0);
    for e in records.iter().flatten() {
        visit_ins(&e.code, &mut |i| {
            if let Ins::CallIndirect(w) = i {
                widest = widest.max(*w)
            }
        });
    }
    let members = |w: usize| -> Vec<usize> {
        let hit = |r: &Option<&Entry>| r.is_some_and(|e| e.env == EnvAccess::Pointer && e.width == w);
        records.iter().enumerate().filter(|(_, r)| hit(r)).map(|(p, _)| p).collect()
    };
    (0..=widest).map(|w| Dispatch { width: w, members: members(w) }).collect()
}

/// name, arity, code, source
type Case = (&'static str, usize, Vec<Ins>, Src<'static>);

/// `\a b. a - b`
fn minus() -> Case {
    ("a - b", 2, vec![Ins::get(0), Ins::get(1), Ins::row("sub")], prim("sub", Box::new(Param(0)), Box::new(Param(1))))
}
/// `\a b. a % b`: the one partial row, its site guarded by `y != 0`
fn rem() -> Case {
    ("a % b", 2, vec![Ins::get(0), Ins::get(1), Ins::row("mod")], prim("mod", Box::new(Param(0)), Box::new(Param(1))))
}
/// `\a b. if a < b then a * 2 else b + 1`
fn branch() -> Case {
    let code = vec![Ins::get(0), Ins::get(1), Ins::row("lt"), Ins::If(vec![Ins::get(0), Ins::konst(2), Ins::row("mul")], vec![Ins::get(1), Ins::konst(1), Ins::row("add")])];
    let src = iff(
        "lt",
        Box::new(Param(0)),
        Box::new(Param(1)),
        Box::new(prim("mul", Box::new(Param(0)), Box::new(Lit(2)))),
        Box::new(prim("add", Box::new(Param(1)), Box::new(Lit(1)))),
    );
    ("branch", 2, code, src)
}

/// Prove and check one case on a `CHECK_STACK` thread: `Err` is the generator's refusal or the kernel's.
fn run(n: usize, (_, arity, code, src): &Case) -> Result<(), String> {
    run_with(n, *arity, code, &|w| {
        let src = src.clone();
        Box::new(move |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(w, e, c, mu, &src, k))
    })
}

/// `run` with the source function built by `mk` from the machine (made on the checking thread), so a test can hand
/// the walk a source `cps` would not build.
fn run_with(n: usize, arity: usize, code: &[Ins], mk: &(dyn for<'m> Fn(&'m Machine<'static>) -> Box<SrcFn<'m>> + Sync)) -> Result<(), String> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn_scoped(s, || {
                let t = crate::wasm::table();
                let w = Machine { n, fw: 0, table: t };
                let entry = Entry { width: arity, env: EnvAccess::Direct, code: code.to_vec() };
                let f = mk(&w);
                let module = [Some(ModEntry { entry: &entry, src: &*f })];
                let stmt = statement(&w, &module, 0, &by_width(&records_of(&module)));
                let proof = prove(&w, &module, 0, &by_width(&records_of(&module)))?;
                holds(&proof, &stmt)
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

#[test]
fn prove_accepts_straight_line_and_if() {
    for n in [8, 64] {
        for case in [minus(), rem(), branch()] {
            run(n, &case).unwrap_or_else(|e| panic!("n={n} {}: {e}", case.0));
        }
    }
}

/// `\a b. a % b`'s source with a wrong guard, built as `cps` builds it (`y` marked, `k(op x y)` first): the condition
/// the literal 1 in place of `dom x y`, or (`vacuous`) the else `k(op x y)` in place of `z`.
fn wrong_guard<'m>(w: &'m Machine<'static>, vacuous: bool) -> Box<SrcFn<'m>> {
    Box::new(move |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| {
        let row = w.table.row("mod").unwrap();
        let x = e.params[0];
        let y = c.mark(c.at(e.params[1]));
        let op = (row.meaning)(c, w, 0);
        let kk = k(c, app2(op, c.at(x), c.at(y)), mu);
        let dom = app2(constant_n(row.dom.circuit, w.n), c.at(x), c.at(y));
        if vacuous { e.choose(c, dom, kk, kk) } else { e.choose(c, lit(1, 1), kk, c.at(e.z)) }
    })
}
fn guard_always<'m>(w: &'m Machine<'static>) -> Box<SrcFn<'m>> {
    wrong_guard(w, false)
}
fn guard_vacuous<'m>(w: &'m Machine<'static>) -> Box<SrcFn<'m>> {
    wrong_guard(w, true)
}

/// The machine's guard is the table's; a source whose guard differs (always taken, or with no else of its own) is
/// refused by the walk.
#[test]
fn prove_refuses_a_wrong_guard() {
    let (_, arity, code, _) = rem();
    let cases = [
        ("condition 1", guard_always as for<'a> fn(&'a Machine<'static>) -> Box<SrcFn<'a>>, "body: the branch conditions differ"),
        ("else k(op x y)", guard_vacuous, "body/else: the machine is stuck but the source returns"),
    ];
    for (name, mk, want) in cases {
        let err = run_with(8, arity, &code, &mk).expect_err(name);
        assert_eq!(err.to_string(), want, "{name}");
    }
}

/// `z` pinned: out of `mod`'s domain the source side answers the statement's `z`, not `k(op x y)`. The gate shows the
/// machine equals the source, both reading `z` from one binder, so a wrong else on both sides would pass it.
#[test]
fn out_of_domain_answers_z() {
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(|| {
            let n = 8;
            let w0 = Machine { n, fw: 0, table: crate::wasm::table() };
            let (_, arity, code, src) = rem();
            let entry = Entry { width: arity, env: EnvAccess::Direct, code };
            let f = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(&w0, e, c, mu, &src, k);
            let module = [Some(ModEntry { entry: &entry, src: &f })];
            let tables = by_width(&records_of(&module));
            let w = widen(&w0, &module, &tables);
            // R z Mem al nx ld st a mu ks
            let mut tys = vec![ty!(|_c, _x| sort(0)), ty!(|c, x| c.at(x[0]))];
            tys.extend(statement::mem_tys(w, 2));
            tys.extend(vec![
                ty!(|_c, _x| bv_ty(n)),
                ty!(|c, x| w.mem(c, x[2])),
                ty!(|c, x| arrow(bv_ty(n), arrow(w.mem(c, x[2]), c.at(x[0])))),
            ]);
            let got = tele(&mut Cx::default(), &tys, &mut vec![], &lam, &mut |c, x| {
                let fuel = c.mark(nat2_lit(2));
                let ch = c.mark(choose_fn());
                let sc = Ctxt::new(c, w, &module, &tables, ch, fuel, x[0], x[1], MemMarks::of(x, 2)).real(c, 0).sc;
                app(app3(c.at(sc), c.at(x[7]), lit(n, 0), c.at(x[8])), c.at(x[9]))
            });
            let want = tele(&mut Cx::default(), &tys, &mut vec![], &lam, &mut |c, x| c.at(x[1]));
            assert!(def_eq(&got, &want), "a % 0 does not answer z");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn prove_refuses_a_swapped_if_and_a_wrong_row() {
    let mut swapped = branch();
    let Ins::If(t, e) = swapped.2.last_mut().unwrap() else { panic!() };
    std::mem::swap(t, e);
    let mut wrong = minus();
    wrong.2[2] = Ins::row("add");
    for case in [swapped, wrong] {
        let err = run(8, &case).expect_err(case.0);
        assert!(err.starts_with("body"), "{}: the refusal names the path: {err}", case.0);
    }
}

/// `rec f n acc = if n <= 0 then acc else f (n - 1) (acc + n)`, its code pushing the arguments left to right.
fn sum_loop() -> Case {
    let code = vec![
        Ins::get(0), Ins::konst(0), Ins::row("le"),
        Ins::If(vec![Ins::get(1)], vec![Ins::get(0), Ins::konst(1), Ins::row("sub"), Ins::get(1), Ins::get(0), Ins::row("add"), Ins::Call(0)]),
    ];
    let again = Call(None, vec![prim("sub", Box::new(Param(0)), Box::new(Lit(1))), prim("add", Box::new(Param(1)), Box::new(Param(0)))]);
    let src = iff("le", Box::new(Param(0)), Box::new(Lit(0)), Box::new(Param(1)), Box::new(again));
    ("sum loop", 2, code, src)
}
/// `rec f n = if n <= 1 then 1 else n * f (n - 1)`: a non-tail self-call.
fn factorial() -> Case {
    let code = vec![
        Ins::get(0), Ins::konst(1), Ins::row("le"),
        Ins::If(vec![Ins::konst(1)], vec![Ins::get(0), Ins::get(0), Ins::konst(1), Ins::row("sub"), Ins::Call(0), Ins::row("mul")]),
    ];
    let again = Call(None, vec![prim("sub", Box::new(Param(0)), Box::new(Lit(1)))]);
    let src = iff(
        "le",
        Box::new(Param(0)),
        Box::new(Lit(1)),
        Box::new(Lit(1)),
        Box::new(prim("mul", Box::new(Param(0)), Box::new(again))),
    );
    ("factorial", 1, code, src)
}

#[test]
fn prove_accepts_a_sum_loop_and_factorial() {
    for n in [8, 64] {
        for case in [sum_loop(), factorial()] {
            run(n, &case).unwrap_or_else(|e| panic!("n={n} {}: {e}", case.0));
        }
    }
}

/// The sum loop's two argument computations exchanged: slot 0 then holds `acc + n`, not `n - 1`.
#[test]
fn prove_refuses_a_swapped_call_argument() {
    let mut swapped = sum_loop();
    let Ins::If(_, e) = swapped.2.last_mut().unwrap() else { panic!() };
    let (first, second) = (e[..3].to_vec(), e[3..6].to_vec());
    e.splice(..6, second.into_iter().chain(first));
    let err = run(8, &swapped).expect_err("swapped call arguments");
    assert!(err.starts_with("body") && err.contains("local 0"), "the refusal names the path and the slot: {err}");
}

/// A two-entry module: the callee `\a b. a - b` at position 0 and the entry `\x. (g x 1) * 2` at position 1, whose
/// callee law the entry's proof takes as a hypothesis and the callee's proof discharges. `swap` makes the entry's
/// code pass its arguments the other way round.
fn two_entries(n: usize, swap: bool) -> Result<(), String> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn_scoped(s, || {
                let t = crate::wasm::table();
                let w = Machine { n, fw: 0, table: t };
                let callee = Entry { width: 2, env: EnvAccess::Direct, code: vec![Ins::get(0), Ins::get(1), Ins::row("sub")] };
                let args = if swap { vec![Ins::konst(1), Ins::get(0)] } else { vec![Ins::get(0), Ins::konst(1)] };
                let main = Entry { width: 1, env: EnvAccess::Direct, code: [args, vec![Ins::Call(0), Ins::konst(2), Ins::row("mul")]].concat() };
                let g_src = prim("sub", Box::new(Param(0)), Box::new(Param(1)));
                let f_src = prim("mul", Box::new(Call(Some(0), vec![Param(0), Lit(1)])), Box::new(Lit(2)));
                let gf = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(&w, e, c, mu, &g_src, k);
                let ff = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(&w, e, c, mu, &f_src, k);
                let module = [Some(ModEntry { entry: &callee, src: &gf }), Some(ModEntry { entry: &main, src: &ff })];
                let stmt = statement(&w, &module, 1, &by_width(&records_of(&module)));
                let proof = prove(&w, &module, 1, &by_width(&records_of(&module)))?;
                holds(&proof, &stmt)
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

#[test]
fn prove_takes_a_callee_by_its_closed_proof() {
    for n in [8, 64] {
        two_entries(n, false).unwrap_or_else(|e| panic!("n={n}: {e}"));
    }
    let err = two_entries(8, true).expect_err("the entry passes its arguments the wrong way round");
    assert!(err.starts_with("body") && err.contains("local 0"), "{err}");
}

/// The sum loop's real proof against a statement stated under `cl`: the proof is built under the real clauses, so a
/// weakened statement is a different proposition and the kernel must refuse it (O3).
fn sum_loop_against(cl: &Clauses) -> Result<(), String> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn_scoped(s, || {
                let t = crate::wasm::table();
                let w = Machine { n: 8, fw: 0, table: t };
                let (_, arity, code, src) = sum_loop();
                let entry = Entry { width: arity, env: EnvAccess::Direct, code };
                let f = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(&w, e, c, mu, &src, k);
                let module = [Some(ModEntry { entry: &entry, src: &f })];
                holds(&prove(&w, &module, 0, &by_width(&records_of(&module)))?, &statement_with(&w, &module, 0, &by_width(&records_of(&module)), cl))
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

/// A relation that never reads the machine's continuation: `ks a = ks a`.
fn relate_ignores_k(c: &mut Cx, r: At, _km: At, ks: At, a: At, mu: At) -> Expr {
    id(c.at(r), app2(c.at(ks), c.at(a), c.at(mu)), app2(c.at(ks), c.at(a), c.at(mu)))
}

#[test]
fn the_fixed_clauses_state_what_the_proof_proves() {
    sum_loop_against(&FIXED).expect("the sum loop's proof against the unweakened statement");
}

#[test]
fn a_relation_that_ignores_the_continuation_breaks_the_proof() {
    let cl = Clauses { relate: relate_ignores_k, ..FIXED };
    sum_loop_against(&cl).expect_err("the proof is of the statement with the real relation");
}

#[test]
fn an_unquantified_fuel_breaks_the_proof() {
    let cl = Clauses { quantify_fuel: false, ..FIXED };
    sum_loop_against(&cl).expect_err("the proof is of the statement for every fuel");
}

/// `\a. a` through `extend` then `wrap`, built as `cps` builds a site: `k(wrap(extend a))`, behind a `choose` when `guarded`.
fn unary_source<'m>(w: &'m Machine<'static>, guarded: bool) -> Box<SrcFn<'m>> {
    Box::new(move |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| {
        let un = |c: &mut Cx, name: &str, x: Expr| app((w.table.row(name).unwrap().meaning)(c, w, 0), x);
        let inner = un(c, "extend", c.at(e.params[0]));
        let out = un(c, "wrap", inner);
        let kk = k(c, out, mu);
        if guarded { e.choose(c, lit(1, 1), kk, c.at(e.z)) } else { kk }
    })
}
fn unary_plain<'m>(w: &'m Machine<'static>) -> Box<SrcFn<'m>> {
    unary_source(w, false)
}
fn unary_guarded<'m>(w: &'m Machine<'static>) -> Box<SrcFn<'m>> {
    unary_source(w, true)
}

/// A unary row's site is unguarded: `[get 0, extend, wrap]` is proved against a source answering `k(wrap(extend x))`,
/// and refused against the same source behind a `choose` (the machine returns where the source branches).
#[test]
fn a_unary_site_adds_no_branch() {
    let code = [Ins::get(0), Ins::row("extend"), Ins::row("wrap")];
    for n in [8, 64] {
        run_with(n, 1, &code, &unary_plain).unwrap_or_else(|e| panic!("n={n}: {e}"));
    }
    let err = run_with(8, 1, &code, &unary_guarded).expect_err("a guard the machine does not have");
    assert_eq!(err, "body: the machine returns but the source branches");
}

/// One record of a module under test and the mirror source it must simulate; the position is the index.
type Rec = (Entry, Src<'static>);

/// The statement built under the probe and given `choose_fn` (`statement::through_probe`) is the one built with
/// `choose_fn` in place of the probe: the probe changes how the terms lift, not what they say (decision r1). A choice
/// that always takes the else branch states something else. The kernel's inferred type of the proof is the statement
/// itself (`==`, not only `def_eq`), the terms the check's final comparison meets: built with `choose_fn` in place of
/// the probe, the statement lifts apart from the proof and that comparison must unfold both (decision t2).
#[test]
fn the_probe_built_statement_is_the_inline_one() {
    let mut modules: Vec<Vec<Rec>> =
        [branch(), sum_loop(), factorial()].into_iter().map(|(_, arity, code, src)| vec![rec(arity, EnvAccess::Direct, code, src)]).collect();
    modules.push(dyn_records());
    for recs in &modules {
        let k = recs.len() - 1;
        on_module(64, recs, |w, module, tb| {
            let probe = statement(w, module, k, tb);
            let inline_with = |ch: Expr| {
                let mut c = Cx::default();
                let ch = c.mark(ch);
                statement_in(&mut c, ch, w, module, k, tb, &FIXED)
            };
            let inline = inline_with(choose_fn());
            assert!(def_eq(&probe, &inline), "entry {k}: the probe-built statement is the inline one");
            let proof = prove(w, module, k, tb).unwrap_or_else(|e| panic!("entry {k}: {e}"));
            let inferred = tatic_kernel::infer(&tatic_kernel::Ctx::new(), &proof).unwrap_or_else(|e| panic!("entry {k}: {e}"));
            assert!(inferred == probe, "entry {k}: the proof's inferred type is the statement as built");
            assert!(inferred != inline, "entry {k}: the inline statement lifts apart from the proof");
            let else_only = Cx::default().lam(sort(0), |c, r| c.lam(bv_ty(1), |c, _| c.lam(c.at(r), |c, _| c.lam(c.at(r), |c, e| c.at(e)))));
            assert!(!def_eq(&probe, &inline_with(else_only)), "entry {k}: a choice that ignores the condition states something else");
        });
    }
}

/// `f` over the module `recs`, on a `CHECK_STACK` thread, each record's source function built by `cps`.
fn on_module<T: Send>(n: usize, recs: &[Rec], f: impl FnOnce(&Machine<'static>, &[Option<ModEntry>], &[Dispatch]) -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn_scoped(s, || {
                let w = Machine { n, fw: 0, table: crate::wasm::table() };
                let fs: Vec<Box<SrcFn>> = recs
                    .iter()
                    .map(|(_, src)| {
                        let (src, w) = (src.clone(), &w);
                        Box::new(move |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(w, e, c, mu, &src, k)) as Box<SrcFn>
                    })
                    .collect();
                let module: Vec<Option<ModEntry>> = recs.iter().zip(&fs).map(|((e, _), f)| Some(ModEntry { entry: e, src: &**f })).collect();
                f(&w, &module, &by_width(&records_of(&module)))
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

fn rec(arity: usize, env: EnvAccess, code: Vec<Ins>, src: Src<'static>) -> Rec {
    (Entry { width: arity, env, code }, src)
}

/// `\f. f 5 .. 5` (`args` fives) as the lowering emits it: the head's environment half (`shr_u 32`, `wrap`), the
/// arguments, the head again as an index (`wrap`), then the dispatch at the callee's width, the env word and the arguments.
fn apply_code(args: usize) -> Vec<Ins> {
    [vec![Ins::get(0), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap")], vec![Ins::konst(5); args], vec![Ins::get(0), Ins::row("wrap"), Ins::CallIndirect(args + 1)]].concat()
}
fn apply_fives(args: usize, members: Vec<usize>) -> Src<'static> {
    app_(Box::new(Param(0)), vec![Lit(5); args], members)
}

/// The base module of the dynamic-call tests: `\x. x + 1` reached through an environment pointer (position 0: its env
/// word in slot 0, width 2), a direct-only `\a b c. a` (1), and the entry `\f. f 5` (2).
fn dyn_records() -> Vec<Rec> {
    vec![
        rec(2, EnvAccess::Pointer, vec![Ins::get(1), Ins::konst(1), Ins::row("add")], prim("add", Box::new(Param(1)), Box::new(Lit(1)))),
        rec(3, EnvAccess::Direct, vec![Ins::get(0)], Param(0)),
        rec(1, EnvAccess::Direct, apply_code(1), apply_fives(1, vec![0])),
    ]
}

/// Whether the entry `k`'s real machine side `hc` and source side `sc`, at fuel 3 and the head word `head`, both answer `z`.
fn answers_z(recs: &[Rec], k: usize, head: u128) -> (bool, bool) {
    let n = 64;
    on_module(n, recs, |w0, module, tb| {
        let w = widen(w0, module, tb);
        let tys = || -> Vec<Ty> {
            let mut tys = vec![ty!(|_c, _x| sort(0)), ty!(|c, x| c.at(x[0]))];
            tys.extend(statement::mem_tys(w, 2));
            tys.extend(vec![
                ty!(|c, x| w.mem(c, x[2])),
                ty!(|c, x| arrow(bv_ty(n), arrow(w.mem(c, x[2]), c.at(x[0])))),
                ty!(|c, x| arrow(bv_ty(n), arrow(w.mem(c, x[2]), c.at(x[0])))),
            ]);
            tys
        };
        let want = tele(&mut Cx::default(), &tys(), &mut vec![], &lam, &mut |c, x| c.at(x[1]));
        let side = |machine: bool| {
            let got = tele(&mut Cx::default(), &tys(), &mut vec![], &lam, &mut |c, x| {
                let fuel = c.mark(nat2_lit(3));
                let ch = c.mark(choose_fn());
                let re = Ctxt::new(c, w, module, tb, ch, fuel, x[0], x[1], MemMarks::of(x, 2)).real(c, k);
                if machine {
                    app3(c.at(re.hc), w.frame(&[lit(n, head)]), c.at(x[7]), c.at(x[8]))
                } else {
                    app3(c.at(re.sc), lit(n, head), c.at(x[7]), c.at(x[9]))
                }
            });
            def_eq(&got, &want)
        };
        (side(true), side(false))
    })
}

#[test]
fn prove_takes_a_dynamic_call() {
    let recs = dyn_records();
    on_module(64, &recs, |w, module, tb| {
        let stmt = statement(w, module, 2, tb);
        let proof = prove(w, module, 2, tb)?;
        holds(&proof, &stmt)
    })
    .unwrap_or_else(|e| panic!("{e}"));
}

/// A head outside the width's set answers `z` on both sides, as wasm traps on it: position 1 is not reached through a
/// pointer, 2 is the entry itself, 9 is past the table.
#[test]
fn a_dynamic_call_outside_the_set_answers_z() {
    for head in [1, 2, 9] {
        assert_eq!(answers_z(&dyn_records(), 2, head), (true, true), "head {head}");
    }
}

#[test]
fn a_dynamic_call_of_another_width_answers_z() {
    let mut recs = dyn_records();
    recs[0].0.width = 3;
    // the class of the one call is the width's set, now empty: the source side's `Apply` holds no member either
    recs[2] = rec(1, EnvAccess::Direct, apply_code(1), apply_fives(1, vec![]));
    assert_eq!(answers_z(&recs, 2, 0), (true, true), "the set for width 2 is empty");
}

/// p1 (spec D1a): a table no code of the module names is inert. The statement of each entry of the dynamic-call module over
/// its table list is the same `Expr` as over the list plus one non-empty table that no `CallIndirect` names: a piece's
/// `call_indirect` arm folds only the tables its own code names, so the longer list adds a test to no arm.
#[test]
fn an_unnamed_table_does_not_reach_a_piece() {
    let recs = dyn_records();
    for e in 0..recs.len() {
        let same = on_module(64, &recs, |w, module, tb| {
            let longer: Vec<Dispatch> = tb.iter().cloned().chain([Dispatch { width: 2, members: vec![0] }]).collect();
            statement(w, module, e, tb) == statement(w, module, e, &longer)
        });
        assert!(same, "entry {e}: an unnamed table changed the statement");
    }
}

/// `call_dyn` finds a `Pointer` record and hands it the env word in slot 0: the record answers its env word minus its
/// parameter, so a call that dropped the word, or put it in another slot, would part from the source.
#[test]
fn call_dyn_finds_a_pointer_record_with_its_env_word() {
    let mut recs = dyn_records();
    recs[0] = rec(2, EnvAccess::Pointer, vec![Ins::get(0), Ins::get(1), Ins::row("sub")], prim("sub", Box::new(Param(0)), Box::new(Param(1))));
    on_module(64, &recs, |w, module, tb| {
        shape_check(w.table, &records_of(module), tb)?;
        let proof = prove(w, module, 2, tb)?;
        holds(&proof, &statement(w, module, 2, tb))
    })
    .unwrap_or_else(|e| panic!("{e}"));
}

/// A closure call wider than every record: the frame is widened to it, so building the callee's frame does not trip
/// `frame`'s assert, and the width past the table's answers `z`.
#[test]
fn a_closure_call_wider_than_every_record_answers_z() {
    let mut recs = dyn_records();
    recs[2] = rec(1, EnvAccess::Direct, apply_code(4), apply_fives(4, vec![]));
    assert_eq!(answers_z(&recs, 2, 0), (true, true));
}

/// A machine-side mutant of the closure call: where the shipped `Apply` dispatches (`call_dyn` on the head's index), the
/// code makes a static call of position 0 (the callee the dispatch would reach), with the environment half and the argument.
#[test]
fn prove_refuses_a_dynamic_call_against_a_static_one() {
    let mut recs = dyn_records();
    recs[2].0.code = vec![Ins::get(0), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(5), Ins::Call(0)];
    let err = on_module(64, &recs, |w, module, tb| prove(w, module, 2, tb).map(|_| ())).expect_err("the source dispatches, the code calls");
    assert!(err.contains("the machine calls a function but the source branches"), "{err}");
}

/// The module of the head-once tests: the entry `\x. (g x) 5` over `\a. a` at position 1, whose head is a call (so
/// evaluating it once or twice is observable), with the entry's code `code`; the source reads the head once (D6).
fn head_once_module(code: Vec<Ins>) -> Vec<Rec> {
    let mut recs = dyn_records();
    recs[1] = rec(1, EnvAccess::Direct, vec![Ins::get(0)], Param(0));
    recs[2] = rec(1, EnvAccess::Direct, code, app_(Box::new(Call(Some(1), vec![Param(0)])), vec![Lit(5)], vec![0]));
    recs
}

/// D6: the head is lowered once, into scratch slot 1 (past the entry's width 1), and read back for the environment half
/// and for the index: the code calls the head's function where the source does, once.
#[test]
fn a_closure_call_with_its_head_evaluated_once_holds() {
    let code = vec![Ins::get(0), Ins::Call(1), Ins::set(1), Ins::get(1), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(5), Ins::get(1), Ins::row("wrap"), Ins::CallIndirect(2)];
    let recs = head_once_module(code);
    assert_eq!(recs[2].0.locals(crate::wasm::table()), 2, "the head slot is a local of the entry");
    on_module(64, &recs, |w, module, tb| holds(&prove(w, module, 2, tb)?, &statement(w, module, 2, tb))).unwrap_or_else(|e| panic!("the head evaluated once: {e}"));
}

/// The same module with the head lowered twice, as before D6: the machine makes a call the source, which reads the head
/// once, does not (each machine call needs a source call, and the reverse).
#[test]
fn a_closure_call_with_its_head_evaluated_twice_is_rejected() {
    let code = vec![Ins::get(0), Ins::Call(1), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(5), Ins::get(0), Ins::Call(1), Ins::row("wrap"), Ins::CallIndirect(2)];
    let recs = head_once_module(code);
    let err = on_module(64, &recs, |w, module, tb| prove(w, module, 2, tb).map(|_| ())).expect_err("the head is read once");
    assert!(err.contains("the machine calls a function but the source"), "{err}");
}

/// O3: only a record whose code holds a `Br` (at any depth) gets pad binders, `locals() - width` of them, and only on its
/// own restart rule (`own`, per record, never the module's entry): a callee's rule never does.
#[test]
fn call_rule_pads_only_records_holding_a_br() {
    let t = crate::wasm::table();
    let head_slot = vec![Ins::get(0), Ins::set(1), Ins::get(1)];
    let looping = vec![Ins::get(0), Ins::set(1), Ins::get(1), Ins::konst(0), Ins::row("lt"), Ins::If(vec![Ins::konst(1)], vec![Ins::get(1), Ins::set(0), Ins::Br])];
    let loopless = Entry { width: 1, env: EnvAccess::Direct, code: head_slot };
    let looping = Entry { width: 1, env: EnvAccess::Direct, code: looping };
    assert_eq!((loopless.locals(t), looping.locals(t)), (2, 2));
    assert_eq!((pad(t, &loopless, true), pad(t, &loopless, false)), (0, 0), "a loopless record with a head slot pads nothing");
    assert_eq!((pad(t, &looping, true), pad(t, &looping, false)), (1, 0), "a looping record pads its scratch slots, on its own rule only");
    // a record with no scratch slot pads nothing, whatever its code
    let plain = Entry { width: 2, env: EnvAccess::Direct, code: vec![Ins::get(1), Ins::set(0), Ins::Br] };
    assert_eq!((plain.locals(t), pad(t, &plain, true)), (2, 0));
}

#[test]
fn a_dynamic_cycle_is_found() {
    let reach = vec![Ins::get(1), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(1), Ins::get(1), Ins::row("wrap"), Ins::CallIndirect(2)];
    let (a, mut b) = (Entry { width: 2, env: EnvAccess::Pointer, code: reach.clone() }, Entry { width: 2, env: EnvAccess::Pointer, code: reach });
    let tables = by_width(&[Some(&a), Some(&b)]);
    assert!(call_cycle(&[Some(&a), Some(&b)], &tables).is_some());
    b.code = vec![Ins::get(1)];
    assert_eq!(call_cycle(&[Some(&a), Some(&b)], &tables), None, "a self-edge and an edge to 1 are no cycle");
}

/// `prove` refuses a cyclic module itself, in a release build too, for a caller that skipped the gate's `call_cycle`.
#[test]
fn prove_refuses_a_dynamic_cycle() {
    let reach = vec![Ins::get(1), Ins::konst(32), Ins::row("shr_u"), Ins::row("wrap"), Ins::konst(1), Ins::get(1), Ins::row("wrap"), Ins::CallIndirect(2)];
    let recs = vec![rec(2, EnvAccess::Pointer, reach.clone(), Param(1)), rec(2, EnvAccess::Pointer, reach, Param(1))];
    let err = on_module(64, &recs, |w, module, tb| prove(w, module, 0, tb).map(|_| ())).expect_err("a cycle is refused");
    assert!(err.contains("cycle"), "{err}");
}

/// Factorial in the `Pointer` layout, by hand: the env word in slot 0 (width 2), the parameter read at slot 1, the
/// non-tail self call pushing `local.get 0` first. The machine layer alone: `shape_check`, `prove` and the kernel's
/// `holds` all pass, since a self call into a `Pointer` record pops its env word like any other (D1's table).
#[test]
fn factorial_in_the_pointer_layout_is_proved() {
    let code = vec![
        Ins::get(1), Ins::konst(1), Ins::row("le"),
        Ins::If(vec![Ins::konst(1)], vec![Ins::get(1), Ins::get(0), Ins::get(1), Ins::konst(1), Ins::row("sub"), Ins::Call(0), Ins::row("mul")]),
    ];
    let again = Call(None, vec![Param(0), prim("sub", Box::new(Param(1)), Box::new(Lit(1)))]);
    let src = iff("le", Box::new(Param(1)), Box::new(Lit(1)), Box::new(Lit(1)), Box::new(prim("mul", Box::new(Param(1)), Box::new(again))));
    let recs = vec![rec(2, EnvAccess::Pointer, code, src)];
    on_module(64, &recs, |w, module, tb| {
        shape_check(w.table, &records_of(module), tb)?;
        let proof = prove(w, module, 0, tb)?;
        holds(&proof, &statement(w, module, 0, tb))
    })
    .unwrap_or_else(|e| panic!("{e}"));
}

/// Spec deviation 3 (D3): a return answers the memory too, so a body that `store`s and returns, against a source that
/// returns the memory unchanged, is refused where the two returns are compared.
#[test]
fn a_return_whose_memory_disagrees_is_rejected() {
    let code = [Ins::konst(0), Ins::konst(7), Ins::row("store"), Ins::konst(1)];
    let err = run_with(8, 1, &code, &|w| Box::new(move |c: &mut Cx, _e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| k(c, lit(w.n, 1), mu)))
        .expect_err("the code's memory after the store is not the source's");
    assert!(err.contains("both return, with different values"), "{err}");
}

/// A call continues with the memory the callee answers: a caller whose source drops it (continues with the memory from
/// before the call) parts from the code, which stored in the callee; the returns differ.
#[test]
fn a_call_whose_returned_memory_is_dropped_is_rejected() {
    let err = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn_scoped(s, || {
                let w = Machine { n: 8, fw: 0, table: crate::wasm::table() };
                // the callee `\a. (store a at 0 := a; a)`
                let callee = Entry { width: 1, env: EnvAccess::Direct, code: vec![Ins::konst(0), Ins::get(0), Ins::row("store"), Ins::get(0)] };
                let main = Entry { width: 1, env: EnvAccess::Direct, code: vec![Ins::get(0), Ins::Call(0)] };
                let gf = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| {
                    let a = c.at(e.params[0]);
                    let after = apps(c.at(e.mem.st), vec![mu, lit(w.n, 0), lit(w.n, 0), a]);
                    k(c, a, after)
                };
                let ff = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| e.call(c, 0, &[e.params[0]], mu, &|c, v, _after| k(c, v, mu));
                let module = [Some(ModEntry { entry: &callee, src: &gf }), Some(ModEntry { entry: &main, src: &ff })];
                prove(&w, &module, 1, &by_width(&records_of(&module))).map(|_| ())
            })
            .unwrap()
            .join()
            .unwrap()
    })
    .expect_err("the caller's source continues with the memory from before the call");
    assert!(err.contains("both return, with different values"), "{err}");
}

/// A call hands the callee the memory: a caller whose code stores before the call and whose source calls with the memory
/// from before the store is rejected at the call itself.
#[test]
fn a_call_whose_memory_argument_disagrees_is_rejected() {
    let err = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn_scoped(s, || {
                let w = Machine { n: 8, fw: 0, table: crate::wasm::table() };
                let callee = Entry { width: 1, env: EnvAccess::Direct, code: vec![Ins::get(0)] };
                // the code stores `a` at 0, then calls with `a`
                let main = Entry { width: 1, env: EnvAccess::Direct, code: vec![Ins::konst(0), Ins::get(0), Ins::row("store"), Ins::get(0), Ins::Call(0)] };
                let gf = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| k(c, c.at(e.params[0]), mu);
                // the source calls with the memory from before the store
                let ff = |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| e.call(c, 0, &[e.params[0]], mu, k);
                let module = [Some(ModEntry { entry: &callee, src: &gf }), Some(ModEntry { entry: &main, src: &ff })];
                prove(&w, &module, 1, &by_width(&records_of(&module))).map(|_| ())
            })
            .unwrap()
            .join()
            .unwrap()
    })
    .expect_err("the source calls with the memory from before the store");
    assert!(err.contains("at the call, the source's memory is not the machine's"), "{err}");
}

/// A diamond: position 0 `\a b. a - b` has two callers, 1 `\x. (g0 x 1) * 2` and 2 `\x. (g0 x 2) + 1`, and the entry 3
/// `\x. g1 x + g2 x` calls both. `swap2` makes position 2's code pass its arguments the other way round, so the shared
/// callee's proof is used correctly by one caller and wrongly by the other.
fn diamond(n: usize, swap2: bool) -> Result<(), String> {
    let sub = |a: Src<'static>, b: Src<'static>| prim("sub", Box::new(a), Box::new(b));
    let (c1, c2) = ([Ins::get(0), Ins::konst(1)], if swap2 { [Ins::konst(2), Ins::get(0)] } else { [Ins::get(0), Ins::konst(2)] });
    let recs = vec![
        rec(2, EnvAccess::Direct, vec![Ins::get(0), Ins::get(1), Ins::row("sub")], sub(Param(0), Param(1))),
        rec(1, EnvAccess::Direct, [c1.to_vec(), vec![Ins::Call(0), Ins::konst(2), Ins::row("mul")]].concat(), prim("mul", Box::new(Call(Some(0), vec![Param(0), Lit(1)])), Box::new(Lit(2)))),
        rec(1, EnvAccess::Direct, [c2.to_vec(), vec![Ins::Call(0), Ins::konst(1), Ins::row("add")]].concat(), prim("add", Box::new(Call(Some(0), vec![Param(0), Lit(2)])), Box::new(Lit(1)))),
        rec(1, EnvAccess::Direct, vec![Ins::get(0), Ins::Call(1), Ins::get(0), Ins::Call(2), Ins::row("add")], prim("add", Box::new(Call(Some(1), vec![Param(0)])), Box::new(Call(Some(2), vec![Param(0)])))),
    ];
    on_module(n, &recs, |w, module, tb| {
        let proof = prove(w, module, 3, tb)?;
        holds(&proof, &statement(w, module, 3, tb))
    })
}

#[test]
fn prove_takes_a_callee_with_two_callers() {
    for n in [8, 64] {
        diamond(n, false).unwrap_or_else(|e| panic!("n={n}: {e}"));
    }
    let err = diamond(8, true).expect_err("position 2 passes its arguments the wrong way round");
    assert!(err.starts_with("body") && err.contains("local 0"), "{err}");
}

/// The head scope's guard: a piece, a law hypothesis or a proof asked for under one more binder than the head telescope
/// is refused (it would be born deeper than its other users), and the same asks at the head depth succeed.
#[test]
fn the_head_scope_refuses_a_piece_built_deeper() {
    let recs = vec![rec(2, EnvAccess::Direct, vec![Ins::get(0), Ins::get(1), Ins::row("sub")], prim("sub", Box::new(Param(0)), Box::new(Param(1))))];
    let refused = on_module(8, &recs, |w, module, tb| {
        let w = widen(w, module, tb);
        let refused = std::cell::Cell::new([false; 3]);
        Cx::default().lam(ch_ty(), |c, ch| {
            tele(c, &head_tys(w), &mut vec![], &lam, &mut |c, x| {
                let h = Head::new(c, w, module, tb, ch, x);
                h.real(c, 0);
                h.law(c, 0);
                h.build(c, 0).unwrap();
                c.lam(nat2(), |c, _| {
                    let c = std::cell::RefCell::new(c);
                    // refused by the guard itself, not by some other failure
                    let panics = |f: &dyn Fn()| {
                        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
                            .is_err_and(|p| p.downcast_ref::<String>().is_some_and(|m| m.contains("must be built at the head depth")))
                    };
                    refused.set([
                        panics(&|| {
                            h.real(&mut c.borrow_mut(), 0);
                        }),
                        panics(&|| {
                            h.law(&mut c.borrow_mut(), 0);
                        }),
                        panics(&|| {
                            let _ = h.build(&mut c.borrow_mut(), 0);
                        }),
                    ]);
                    refl(lit(8, 0))
                });
                refl(lit(8, 0))
            })
        });
        refused.get()
    });
    assert_eq!(refused, [true; 3], "a piece, a law and a proof asked for one binder below the head scope are each refused");
}

/// Where both the entry and its callee are wrong, the refusal is the entry's: positions are walked entry first, then
/// callees in order (a callee's own refusal comes after every walk above it).
#[test]
fn the_entrys_refusal_comes_before_its_callees() {
    let wrong_callee = rec(2, EnvAccess::Direct, vec![Ins::get(0), Ins::get(1), Ins::row("sub")], prim("add", Box::new(Param(0)), Box::new(Param(1))));
    let swapped_entry = rec(
        1,
        EnvAccess::Direct,
        vec![Ins::konst(1), Ins::get(0), Ins::Call(0)],
        Call(Some(0), vec![Param(0), Lit(1)]),
    );
    let err = on_module(8, &[wrong_callee, swapped_entry], |w, module, tb| prove(w, module, 1, tb).map(|_| ())).expect_err("both are wrong");
    assert!(err.starts_with("body") && err.contains("local 0"), "the entry's refusal first: {err}");
    let right_entry = rec(1, EnvAccess::Direct, vec![Ins::get(0), Ins::konst(1), Ins::Call(0)], Call(Some(0), vec![Param(0), Lit(1)]));
    let wrong_callee = rec(2, EnvAccess::Direct, vec![Ins::get(0), Ins::get(1), Ins::row("sub")], prim("add", Box::new(Param(0)), Box::new(Param(1))));
    let err = on_module(8, &[wrong_callee, right_entry], |w, module, tb| prove(w, module, 1, tb).map(|_| ())).expect_err("the callee is wrong");
    assert!(err.contains("both return, with different values"), "the callee's refusal when the entry's is fine: {err}");
}

/// A ladder of `depth` diamonds: position 0 is `\x. x - 1`, and each layer `m` adds `a` (`\x. (g_top x) * 2`) and `b`
/// (`\x. (g_top x) + 1`), both calling the layer below's top, and a top `\x. a x + b x`. Returns the kernel work of
/// proving the last top and checking the proof against its statement.
fn ladder_work(depth: usize) -> u64 {
    let mut recs = vec![rec(1, EnvAccess::Direct, vec![Ins::get(0), Ins::konst(1), Ins::row("sub")], prim("sub", Box::new(Param(0)), Box::new(Lit(1))))];
    for m in 1..=depth {
        let below = 3 * m - 3;
        let (a, b) = (3 * m - 2, 3 * m - 1);
        let layer = |op: &'static str, k: i64| {
            rec(
                1,
                EnvAccess::Direct,
                vec![Ins::get(0), Ins::Call(below), Ins::konst(k), Ins::row(op)],
                prim(op, Box::new(Call(Some(below), vec![Param(0)])), Box::new(Lit(k as u128))),
            )
        };
        recs.push(layer("mul", 2));
        recs.push(layer("add", 1));
        recs.push(rec(
            1,
            EnvAccess::Direct,
            vec![Ins::get(0), Ins::Call(a), Ins::get(0), Ins::Call(b), Ins::row("add")],
            prim("add", Box::new(Call(Some(a), vec![Param(0)])), Box::new(Call(Some(b), vec![Param(0)]))),
        ));
    }
    let top = 3 * depth;
    on_module(8, &recs, |w, module, tb| {
        let before = tatic_kernel::work();
        let proof = prove(w, module, top, tb).unwrap();
        holds(&proof, &statement(w, module, top, tb)).unwrap();
        tatic_kernel::work() - before
    })
}

/// A callee's proof is built once however many callers it has (`Head::proofs`): over a ladder of diamonds the work of
/// proving grows by a constant per layer. Without the memo each layer doubles the builds of everything below it.
#[test]
fn prove_work_grows_linearly_in_the_layers_of_diamonds() {
    let (w2, w4, w6) = (ladder_work(2), ladder_work(4), ladder_work(6));
    // linear: w6 - w4 is about w4 - w2; exponential: it is about four times as large
    assert!(w6 - w4 < 2 * (w4 - w2), "work of 2, 4, 6 layers: {w2}, {w4}, {w6}");
}
