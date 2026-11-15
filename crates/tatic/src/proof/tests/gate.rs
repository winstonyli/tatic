//! The gate (`proof::gate`): the covered terms' emitted bodies are `Accepted`, mutated bodies `Rejected` (spec Goal 2),
//! and what the source reading does not take is `NotCovered`.

use tatic_wasm::machine::Ins;

use crate::jit::compile::{compile_specialised, CompiledFragment};
use crate::lang::term::{Hash, PrimOp, TermStore};
use crate::jit::JitEngine;
use crate::proof::gate::{build_within, gate, Layer, Verdict, CALL_WEIGHT, MAX_GATE_TREE};
use crate::support::samples::{
    a_capturing_closure_call, a_pap_capturing, capturing_closure_loop, factorial, fib, inc, partial_application_loop,
    redundant_arithmetic_recursion, source, straight_line,
    non_tail_closure_carrying_recursion, tail_recursive_loop_with_if_between_closures_self_call_arg,
    tail_recursive_loop_with_pap_producing_root_self_call_arg, twice, twice_inc_5,
};
use crate::testing::ins_mutate::with_entry;
use crate::testing::test_corpus::doubling;

/// The term the gate sees (the specialised one, if `specialise` changed it) and its compiled fragment.
pub(super) fn compiled(build: &dyn Fn(&mut TermStore) -> Hash) -> (TermStore, Hash, CompiledFragment) {
    let mut s = TermStore::new();
    let h = build(&mut s);
    let c = compile_specialised(&s, h).expect("compiles");
    match c.specialised {
        Some((s2, h2)) => (s2, h2, c.frag),
        None => (s, h, c.frag),
    }
}

/// Goal 1's five terms, by name, with their arity.
pub(super) fn the_five() -> Vec<(&'static str, Box<dyn Fn(&mut TermStore) -> Hash>, usize)> {
    vec![
        ("inc", Box::new(inc), 1),
        ("doubling_4", Box::new(|s: &mut TermStore| doubling(s, 4)), 1),
        ("straight_line", Box::new(straight_line), 2),
        ("a_capturing_closure_call", Box::new(a_capturing_closure_call), 1),
        ("a_pap_capturing", Box::new(a_pap_capturing), 1),
    ]
}

#[test]
fn gate_accepts_the_fragment_table() {
    let mut table = the_five();
    table.push(("a - b", Box::new(|s: &mut TermStore| source(s, r"\a b. a - b")), 2));
    table.push(("third", Box::new(|s: &mut TermStore| source(s, r"\a b c. c")), 3));
    // at the tree bound: 2^13 nodes
    table.push(("doubling_12", Box::new(|s: &mut TermStore| doubling(s, 12)), 1));
    table.push((
        "a + MIN",
        Box::new(|s: &mut TermStore| {
            let (a, m) = (s.var(0), s.lit(i64::MIN));
            let e = s.prim(PrimOp::Add, a, m);
            s.abs(e)
        }),
        1,
    ));
    for (name, build, arity) in table {
        let (s, h, frag) = compiled(&*build);
        assert_eq!(frag.arity, arity, "{name}");
        assert_eq!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::Accepted, "{name}: the gate should accept its emitted body");
    }
}

/// The check's kernel work (`tatic_kernel::work`) about doubles with the tree: a shift memo that skipped unshared
/// nodes re-shifted each program suffix at every step, 4x per doubling (doc 15, "Why the check grew 4x per doubling").
/// The bound is under 2.1, the log factor's size: the ratio rises toward 2.0 from below (1.68 to 1.97, doc 15, "Where
/// the check's wall time goes past linear").
#[test]
fn gate_check_work_is_linear_in_the_tree() {
    let work = |d: u32| {
        let (s, h, frag) = compiled(&move |s: &mut TermStore| doubling(s, d));
        tatic_kernel::scoped(|| {
            let (p, st) = built(&s, h, &frag);
            let w0 = tatic_kernel::work();
            assert!(tatic_wasm::encoding::holds(&p, &st).is_ok(), "doubling_{d} should check");
            tatic_kernel::work() - w0
        })
    };
    let w: Vec<u64> = (7..=9).map(work).collect();
    println!("check work, doubling_7 to doubling_9: {w:?}");
    for i in 1..w.len() {
        let r = w[i] as f64 / w[i - 1] as f64;
        assert!(r < 2.05, "check work grew {r:.2}x from doubling_{} to doubling_{}: {w:?}", 6 + i, 7 + i);
    }
}

/// The statement's kernel work (`tatic_kernel::work`) about doubles with the tree too: rebuilding each stack slot's word
/// type and each operator's circuit per instruction added a log factor, 2.1x per doubling (doc 15, "Why the build grew
/// 2.2x per doubling").
#[test]
fn gate_build_work_is_linear_in_the_tree() {
    let work = |d: u32| {
        let (s, h, frag) = compiled(&move |s: &mut TermStore| doubling(s, d));
        tatic_kernel::scoped(|| {
            let w0 = tatic_kernel::work();
            let _ = built(&s, h, &frag);
            tatic_kernel::work() - w0
        })
    };
    let w: Vec<u64> = (9..=11).map(work).collect();
    println!("build work, doubling_9 to doubling_11: {w:?}");
    for i in 1..w.len() {
        let r = w[i] as f64 / w[i - 1] as f64;
        assert!(r < 2.05, "build work grew {r:.2}x from doubling_{} to doubling_{}: {w:?}", 8 + i, 9 + i);
    }
}

/// `\a. if a == 0 then 7 else if a == 1 then 8 else ... else a` at depth `d`.
fn if_chain_src(d: usize) -> String {
    let mut e = "a".to_string();
    for k in (0..d).rev() {
        e = format!("if a == {k} then {} else {e}", k + 7);
    }
    format!(r"\a. {e}")
}

/// `\a b. a % (b % (a % .. b))` at depth `d`: every `%` holds the rest of the chain as its divisor.
fn right_mod_chain(d: usize) -> String {
    let mut e = "b".to_string();
    for k in 0..d {
        e = format!("({} % {e})", if k % 2 == 0 { "a" } else { "b" });
    }
    format!(r"\a b. {e}")
}

/// `\a b. ((b % a) % b) % ..` at depth `d`: every `%` holds the rest of the chain as its dividend.
fn left_mod_chain(d: usize) -> String {
    let mut e = "b".to_string();
    for k in 0..d {
        e = format!("({e} % {})", if k % 2 == 0 { "a" } else { "b" });
    }
    format!(r"\a b. {e}")
}

/// `src` at depths 16, 32, 64 is accepted, and its check and build work (`tatic_kernel::work`) each grow under 2.2x per
/// doubling of depth.
fn assert_linear(name: &str, src: fn(usize) -> String) {
    assert_linear_in(name, [16, 32, 64].map(|d| (d as u64, src(d))));
}

/// Each `(size, source)` row is accepted, and its check and build work grow under 1.1 times the growth of its size from
/// the row before, asserted as each row is measured, so a superlinear walk fails at the first row it breaks.
fn assert_linear_in<const R: usize>(name: &str, rows: [(u64, String); R]) {
    let mut w: Vec<(u64, bool, u64, u64)> = vec![];
    for (n, src) in rows {
        let (ok, check, build) = big(move || {
            let (s, h, frag) = compiled(&move |s: &mut TermStore| crate::support::samples::source(s, &src));
            tatic_kernel::scoped(|| {
                let b0 = tatic_kernel::work();
                let (p, st) = built(&s, h, &frag);
                let b1 = tatic_kernel::work();
                let ok = tatic_wasm::encoding::holds(&p, &st).is_ok();
                (ok, tatic_kernel::work() - b1, b1 - b0)
            })
        });
        w.push((n, ok, check, build));
        assert!(ok, "the {name} should check: {w:?}");
        if let [.., a, b] = w[..] {
            let (rc, rb, cap) = (b.2 as f64 / a.2 as f64, b.3 as f64 / a.3 as f64, 1.1 * b.0 as f64 / a.0 as f64);
            assert!(rc < cap, "{name}: check work grew {rc:.2}x from size {} to {}: {w:?}", a.0, b.0);
            assert!(rb < cap, "{name}: build work grew {rb:.2}x from size {} to {}: {w:?}", a.0, b.0);
        }
    }
    println!("{name} (size, accepted, check work, build work): {w:?}");
}

/// A nested if-else chain's check and build work double with its depth. Three costs made each 2.3x to 3.6x per doubling
/// (about 3.8x at depth 128 on main): `cong` put the proofs of a branch's two arms under three binders (J on each), so a
/// chain of `d` branches shifted `d` nested proofs `d` times; `choose` unfolded its arguments (a branch holds the rest of
/// the program) under its own binders; and the final comparison of the proof's type (the real choice at the probe) with
/// the statement then reduced both `choose`s, shifting the rest of the program at each branch again.
#[test]
fn gate_check_work_is_linear_in_an_if_chain() {
    assert_linear("if chain", if_chain_src);
}

/// A nested `%` chain, right and left, is linear too: every Word site is a guard the walk steps through, and the
/// guards nest as the if chain's branches do.
#[test]
fn gate_work_is_linear_in_a_mod_chain() {
    assert_linear("right % chain", right_mod_chain);
    assert_linear("left % chain", left_mod_chain);
}

/// `(proof, statement)` for a fragment term and its emitted body, built apart from the check and past the budget, so
/// the measurements can see work beyond it.
pub(super) fn built(s: &TermStore, h: Hash, frag: &CompiledFragment) -> (tatic_kernel::Expr, tatic_kernel::Expr) {
    let (st, p) = build_within(tatic_wasm::wasm::table(), s, h, frag, u64::MAX).expect("a covered term with a well-formed body");
    (p.expect("the generator proves a fragment term"), st)
}

/// `(build ms, check ms, accepted)` for one gate run, best of `reps`.
fn time_gate(s: &TermStore, h: Hash, frag: &CompiledFragment, reps: usize) -> (f64, f64, bool) {
    let mut best = (f64::MAX, f64::MAX, true);
    for _ in 0..reps {
        let (b, c, ok) = tatic_kernel::scoped(|| {
            let t0 = std::time::Instant::now();
            let (p, st) = built(s, h, frag);
            let t1 = std::time::Instant::now();
            let ok = tatic_wasm::encoding::holds(&p, &st).is_ok();
            ((t1 - t0).as_secs_f64() * 1e3, t1.elapsed().as_secs_f64() * 1e3, ok)
        });
        best = (best.0.min(b), best.1.min(c), best.2 && ok);
    }
    best
}

/// Section 8's measurements: `inc`, `doubling(d)` up to the tree cap (`MAX_GATE_TREE`, d = 12), and `Mul`. Prints
/// `name build_ms check_ms ok` lines; run through the wrapper.
#[test]
#[ignore]
fn measure_gate_costs() {
    let (s, h, frag) = compiled(&inc);
    let (b, k, ok) = time_gate(&s, h, &frag, 5);
    println!("inc {b:.2} {k:.2} {ok}");
    for d in 1..=12u32 {
        let r = std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn(move || {
                let (s, h, frag) = compiled(&move |s: &mut TermStore| doubling(s, d));
                time_gate(&s, h, &frag, 3)
            })
            .unwrap()
            .join()
            .unwrap();
        println!("doubling_{d} {:.2} {:.2} {}", r.0, r.1, r.2);
        if r.0 + r.1 > 60_000.0 {
            println!("doubling: skipped d > {d} (over 60 s)");
            break;
        }
    }
    let mut muls: Vec<(String, String)> = [
        ("mul a b", r"\a b. a * b"),
        ("mul in an arm", r"\a b. if a < b then a * b else a"),
        // a product of symbolic products, shared and not
        ("mul square shared", r"\a b. (a * b) * (a * b)"),
        ("mul square", r"\a b. (a * b) * (b * a)"),
    ]
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .into();
    // a chain of k products, each operand already symbolic
    muls.extend((2..=8).map(|k| (format!("mul chain {k}"), format!(r"\a b. a{}", " * b".repeat(k)))));
    for (name, src) in muls {
        let (s, h, frag) = compiled(&move |s: &mut TermStore| source(s, &src));
        let (b, k, ok) = time_gate(&s, h, &frag, 1);
        println!("{name} {b:.2} {k:.2} {ok}");
        if b + k > 60_000.0 {
            println!("mul: skipped the rest after {name} (over 60 s)");
            break;
        }
    }
}

/// The go/no-go's measurement (docs/superpowers/plans/2026-11-11-v08-recursion-once.md, T9 step 5): `doubling(12)` built
/// and checked once on a `CHECK_STACK` thread; prints `build_ms <x> check_ms <y>`. Run timed, from a copied exe.
#[test]
#[ignore]
fn time_doubling_12() {
    let (b, k, ok) = std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(|| {
            let (s, h, frag) = compiled(&|s: &mut TermStore| doubling(s, 12));
            time_gate(&s, h, &frag, 1)
        })
        .unwrap()
        .join()
        .unwrap();
    assert!(ok, "doubling(12) should check");
    println!("build_ms {b:.1} check_ms {k:.1}");
}

/// T13 step 3, T14 step 3: `name cost build_ms check_ms` for the Goal 1 and Goal 2 targets, the five, `doubling(12)` and the held-out terms,
/// each best of 3 on a `CHECK_STACK` thread; `cost` is the gate's (tree plus `CALL_WEIGHT` per call site). Run timed,
/// from a copied exe.
#[test]
#[ignore]
fn time_targets() {
    use crate::testing::test_corpus::{held_out_a, held_out_b};
    type Build = Box<dyn Fn(&mut TermStore) -> Hash + Send>;
    let rows: Vec<(&'static str, Build)> = vec![
        ("capturing_closure_loop", Box::new(capturing_closure_loop)),
        ("partial_application_loop", Box::new(partial_application_loop)),
        ("factorial", Box::new(factorial)),
        ("redundant_arithmetic_recursion", Box::new(redundant_arithmetic_recursion)),
        ("fib", Box::new(fib)),
        ("held_out_a", Box::new(held_out_a)),
        ("held_out_b", Box::new(held_out_b)),
        ("doubling_12", Box::new(|s| doubling(s, 12))),
        ("inc", Box::new(inc)),
        ("doubling_4", Box::new(|s| doubling(s, 4))),
        ("straight_line", Box::new(straight_line)),
        ("a_capturing_closure_call", Box::new(a_capturing_closure_call)),
        ("a_pap_capturing", Box::new(a_pap_capturing)),
        ("twice_inc_5", Box::new(twice_inc_5)),
        ("let_bound_factorial_10", Box::new(crate::testing::test_corpus::let_bound_factorial_10)),
        ("tail_recursive_loop_with_pap_producing_root_self_call_arg", Box::new(tail_recursive_loop_with_pap_producing_root_self_call_arg)),
    ];
    for (name, b) in rows {
        let (cost, bm, cm, ok) = big(move || {
            let (s, h, frag) = compiled(&*b);
            let cost = crate::proof::gate::module_cost(&s, h, &frag);
            let (bm, cm, ok) = time_gate(&s, h, &frag, 3);
            (cost, bm, cm, ok)
        });
        assert!(ok, "{name} should check");
        assert!(cost <= MAX_GATE_TREE, "{name}: cost {cost} is over the budget");
        println!("{name} {cost} {bm:.1} {cm:.1}");
    }
}

/// `doubling(12)` (the tree cap, `MAX_GATE_TREE`) on a default-size 2 MB thread. Alone, since an overflow aborts the exe.
#[test]
#[ignore]
fn measure_stack_2mb() {
    let r = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(|| {
            let (s, h, frag) = compiled(&|s: &mut TermStore| doubling(s, 12));
            time_gate(&s, h, &frag, 1)
        })
        .unwrap()
        .join()
        .unwrap();
    println!("doubling_12 on 2 MB {:.2} {:.2} {}", r.0, r.1, r.2);
}

/// One `doubling(GATE_D)`, built, and checked `GATE_REPS` times (default 1) when `GATE_CHECK=1`: the target of
/// `docs/runs/2026-11-09/scripts/cg.sh` and of the profiles in `docs/runs/2026-11-09/scripts/`. cachegrind counts the
/// whole process, so the check's misses are the difference of the two runs. Each setting comes from the environment or
/// from a `NAME=value` test filter argument, since the elevated profiler runs the exe without the caller's environment
/// (an `--exact` filter that names no test is harmless).
#[test]
#[ignore]
fn measure_cachegrind() {
    let setting = |name: &str| {
        let arg = |a: String| a.strip_prefix(&format!("{name}=")).map(str::to_string);
        std::env::var(name).ok().or_else(|| std::env::args().find_map(arg))
    };
    let d: u32 = setting("GATE_D").expect("GATE_D").parse().unwrap();
    let check = setting("GATE_CHECK").as_deref() == Some("1");
    let reps: u32 = if check { setting("GATE_REPS").map_or(1, |r| r.parse().unwrap()) } else { 1 };
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(move || {
            let (s, h, frag) = compiled(&move |s: &mut TermStore| doubling(s, d));
            for _ in 0..reps {
                tatic_kernel::scoped(|| {
                    let (w, t) = (tatic_kernel::work(), std::time::Instant::now());
                    let (p, st) = built(&s, h, &frag);
                    if check {
                        assert!(tatic_wasm::encoding::holds(&p, &st).is_ok());
                    }
                    let ms = t.elapsed().as_secs_f64() * 1e3;
                    println!("d={d} check={check} work={} ms={ms:.1}", tatic_kernel::work() - w);
                });
            }
        })
        .unwrap()
        .join()
        .unwrap();
}


/// `f` on a thread with the checker's stack, as the JIT's gate runs.
pub(super) fn big<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(f).unwrap().join().unwrap()
}

/// `jit.apply` agrees with the evaluator at each argument list.
pub(super) fn applies_like_eval(s: &TermStore, h: Hash, argss: &[&[i64]]) {
    let mut jit = JitEngine::new();
    for args in argss {
        let (got, want) = (jit.apply(s, h, args), crate::proof::eval::apply_term(s, h, args));
        // a failure is a failure whichever kind the two report (the JIT traps where the evaluator says DivByZero)
        assert!(got == want || (got.is_err() && want.is_err()), "args={args:?}: {got:?} vs {want:?}");
    }
}

#[test]
fn gate_accepts_the_goal_1_targets() {
    type Build = fn(&mut TermStore) -> Hash;
    let targets: [(&str, Build); 5] = [
        ("capturing_closure_loop", capturing_closure_loop),
        ("partial_application_loop", partial_application_loop),
        ("factorial", factorial),
        ("redundant_arithmetic_recursion", redundant_arithmetic_recursion),
        ("fib", fib),
    ];
    for (name, b) in targets {
        let (v, secs) = big(move || {
            let (s, h, frag) = compiled(&b);
            let t = std::time::Instant::now();
            (gate(tatic_wasm::wasm::table(), &s, h, &frag), t.elapsed().as_secs_f64())
        });
        assert_eq!(v, Verdict::Accepted, "{name}");
        println!("{name}: gate {secs:.2} s");
        assert!(secs < 10.0, "{name} took {secs:.1} s");
    }
}

/// `%` is a partial row (`mod`, domain `y != 0`) guarded on both sides, so the gcd samples and a `%` inside an `If`
/// condition's operand are `Accepted`.
#[test]
fn gcd_is_accepted() {
    type Build = Box<dyn Fn(&mut TermStore) -> Hash + Send>;
    let cases: [(&str, Build); 3] = [
        ("gcd", Box::new(crate::support::samples::gcd)),
        ("gcd_with_two_base_cases", Box::new(crate::support::samples::gcd_with_two_base_cases)),
        ("a % b in a condition", Box::new(|s: &mut TermStore| source(s, r"\a b. if a % b == 0 then a else b"))),
    ];
    for (name, b) in cases {
        let v = big(move || {
            let (s, h, frag) = compiled(&*b);
            gate(tatic_wasm::wasm::table(), &s, h, &frag)
        });
        assert_eq!(v, Verdict::Accepted, "{name}");
    }
}

/// Builds `rec f <params> = <body>` from its open body: `Rec(Abs^arity(body))`.
fn rec_of(s: &mut TermStore, arity: usize, body: Hash) -> Hash {
    let mut t = body;
    for _ in 0..arity {
        t = s.abs(t);
    }
    s.rec(t)
}

/// Review Focus 1: a tail call that permutes its arguments.
#[test]
fn gate_accepts_a_permuting_tail_call() {
    let b = |s: &mut TermStore| source(s, "rec f a b = if a <= 0 then b else f b (a - 1)");
    let (s, h, frag) = compiled(&b);
    assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = b(&mut s);
    applies_like_eval(&s, h, &[&[3, 7], &[0, 5]]);
}

/// Review Focus 2: literals at the ends of the `i64` range as call arguments.
#[test]
fn gate_accepts_extreme_literals_in_call_arguments() {
    let b = |s: &mut TermStore| {
        // inside `rec f n acc`: acc is Var(0), n Var(1), f Var(2)
        let (acc, n, f) = (s.var(0), s.var(1), s.var(2));
        let zero = s.lit(0);
        let c = s.prim(PrimOp::Le, n, zero);
        let (min, m1) = (s.lit(i64::MIN), s.lit(-1));
        let (a1, a2) = (s.prim(PrimOp::Add, n, min), s.prim(PrimOp::Add, acc, m1));
        let call = s.app2(f, a1, a2);
        let body = s.if_(c, acc, call);
        rec_of(s, 2, body)
    };
    let (s, h, frag) = compiled(&b);
    assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = b(&mut s);
    applies_like_eval(&s, h, &[&[1, 0], &[-5, 9]]);
}

/// Review Focus 3: a self-call inside a condition.
#[test]
fn gate_accepts_a_call_in_a_condition() {
    let b = |s: &mut TermStore| source(s, "rec f n = if n <= 0 then 1 else if f (n - 1) < 5 then f (n - 1) + 1 else 0");
    let (s, h, frag) = compiled(&b);
    assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = b(&mut s);
    applies_like_eval(&s, h, &[&[3], &[0], &[6]]);
}

/// Review Focus 4: a tail call whose argument holds a non-tail call.
#[test]
fn gate_accepts_mixed_tail_and_non_tail_calls() {
    let b = |s: &mut TermStore| source(s, "rec f n acc = if n <= 0 then acc else f (n - 1) (acc + f (n - 1) 0)");
    let (s, h, frag) = compiled(&b);
    assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = b(&mut s);
    applies_like_eval(&s, h, &[&[4, 1], &[0, 3]]);
}

#[test]
fn a_record_with_an_env_parameter_is_rejected_by_the_shape_check() {
    let (s, h, frag) = compiled(&factorial);
    let frag = with_entry(frag, |e| tatic_wasm::machine::Entry { env: tatic_wasm::machine::EnvAccess::Params(1), ..e });
    assert!(matches!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::Rejected(Layer::Shape, _)));
}

/// A record reached through an environment pointer (a bare-value combinator, printed with `$env`) is a covered shape.
#[test]
fn a_pointer_record_passes_the_shape_check() {
    let get0 = Ins::Row { name: "local.get", operand: 0 };
    let e = tatic_wasm::machine::Entry { arity: 1, env: tatic_wasm::machine::EnvAccess::Pointer, code: vec![get0] };
    assert_eq!(tatic_wasm::machine::shape_check(tatic_wasm::wasm::table(), &[Some(&e)]), Ok(()));
}

/// A direct `call` into such a record would have to push the environment first (decision y1): refused, `PARKED.md`.
#[test]
fn a_direct_call_into_a_pointer_record_is_refused() {
    let (s, h, frag) = compiled(&factorial);
    let frag = with_entry(frag, |e| tatic_wasm::machine::Entry { env: tatic_wasm::machine::EnvAccess::Pointer, ..e });
    let v = gate(tatic_wasm::wasm::table(), &s, h, &frag);
    let Verdict::Rejected(Layer::Shape, why) = &v else { panic!("{v:?}") };
    assert!(why.contains("a direct call into a record reached through an environment pointer"), "{why}");
}

#[test]
fn covered_code_with_raw_or_ill_formed_is_rejected_and_not_installed() {
    let (s, h, frag) = compiled(&factorial);
    let code = frag.entry().code.clone();
    let raw = [code.clone(), vec![Ins::Raw("nop".into())]].concat();
    let short = code[..code.len() - 1].to_vec();
    for (what, bad) in [("a Raw line", raw), ("a dropped last instruction", short)] {
        let f = with_entry(compiled(&factorial).2, |e| tatic_wasm::machine::Entry { code: bad, ..e });
        let v = gate(tatic_wasm::wasm::table(), &s, h, &f);
        assert!(matches!(v, Verdict::Rejected(Layer::Shape, _)), "{what}: {v:?}");
        assert!(!JitEngine::prove_install(&s, h, &f, crate::verify::typing::well_typed(&s, h, f.arity).unwrap()), "{what} was installed");
    }
}

#[test]
fn what_cps_cannot_take_is_not_covered() {
    let cases: Vec<(&str, Box<dyn Fn(&mut TermStore) -> Hash>)> = vec![
        ("a capturing closure", Box::new(|s: &mut TermStore| source(s, r"\x g. g (\y. x + y)"))),
        ("a partial application", Box::new(|s: &mut TermStore| source(s, r"\x. (\a b. a + b) x"))),
        ("an If in an operand", Box::new(|s: &mut TermStore| source(s, r"\a b. 1 + (if a < b then a else b)"))),
        (
            "an If in a condition",
            Box::new(|s: &mut TermStore| source(s, r"\a b. if (if a < b then a else b) < 1 then 1 else 0")),
        ),
        ("a / b (no table row)", Box::new(|s: &mut TermStore| source(s, r"\a b. a / b"))),
        ("a / 0", Box::new(|s: &mut TermStore| source(s, r"\a. a / 0"))),
    ];
    for (name, b) in cases {
        let mut s = TermStore::new();
        let h = b(&mut s);
        // the term's own fragment: a partial application or a capture the specialiser would reduce away still counts
        let frag = crate::jit::compile::try_compile(&s, h);
        // a term that does not compile has no fragment to gate: it goes to the chain on its own
        if let Some(frag) = frag {
            let v = gate(tatic_wasm::wasm::table(), &s, h, &frag);
            assert!(matches!(v, Verdict::NotCovered(_)), "{name}: {v:?}");
        }
        // and the chain decides it, as before: the JIT agrees with the evaluator
        let mut s = TermStore::new();
        let h = b(&mut s);
        let arity = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
        applies_like_eval(&s, h, &[&vec![12; arity], &vec![5; arity]]);
    }
}

#[test]
fn a_term_over_the_budget_is_not_covered() {
    let (s, h, frag) = compiled(&|s: &mut TermStore| doubling(s, 13));
    assert!(crate::jit::compile::tree_size(&s, h) > MAX_GATE_TREE);
    assert!(matches!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::NotCovered(_)));
    let mut s = TermStore::new();
    let h = doubling(&mut s, 13);
    applies_like_eval(&s, h, &[&[3]]);
    // the weight term of `cost`: a self-call term whose tree fits and whose tree plus the call weight does not
    assert!(CALL_WEIGHT > 0, "the fitted weight is a finding for T13 if 0");
    let mut found = false;
    for k in 1..4000usize {
        let src = format!("rec f n = if n <= 0 then 0 else {}", vec!["f (n - 1)"; k].join(" + "));
        let (s, h, frag) = compiled(&move |s: &mut TermStore| source(s, &src));
        let tree = crate::jit::compile::tree_size(&s, h);
        let sites = crate::proof::gate::call_sites(&s, h, &|_| 0, false);
        if tree <= MAX_GATE_TREE && tree + CALL_WEIGHT * sites > MAX_GATE_TREE {
            assert!(matches!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::NotCovered(_)), "k={k}");
            found = true;
            break;
        }
    }
    assert!(found, "no call family member sits between the tree bound and the weighted one");
}

#[test]
fn a_closed_straight_line_term_takes_the_gate() {
    let (s, h, frag) = compiled(&|s: &mut TermStore| source(s, "3 + 4"));
    assert_eq!(frag.arity, 0);
    assert_eq!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::Accepted);
}

#[test]
fn extra_calls_in_covered_code_are_rejected_not_uncovered() {
    let (s, h, frag) = compiled(&factorial);
    let entry = frag.entry_pos;
    let code = frag.entry().code.clone();
    let calls = vec![Ins::Call(entry); 64];
    let appended = [code.clone(), calls.clone()].concat();
    let inserted = [&code[..code.len() - 1], &calls[..], &code[code.len() - 1..]].concat();
    for (what, bad) in [("appended", appended), ("inserted", inserted)] {
        let f = with_entry(compiled(&factorial).2, |e| tatic_wasm::machine::Entry { code: bad, ..e });
        let v = gate(tatic_wasm::wasm::table(), &s, h, &f);
        assert!(matches!(v, Verdict::Rejected(..)), "{what}: {v:?}");
        assert!(!JitEngine::prove_install(&s, h, &f, crate::verify::typing::well_typed(&s, h, f.arity).unwrap()), "{what} was installed");
    }
}

/// The `Call` weight's measurement (plan T12): `rec f n = if n <= 0 then 0 else f (n-1) + .. + f (n-1)` with `k` call
/// sites, `k` in 1, 2, 4 .. 64; prints `k tree_size build_ms check_ms` per `k`. Run from a copied exe through
/// `docs/runs/2026-11-11/scripts/v08-weight-fit.sh`. The fit ran at `CALL_WEIGHT` 0; with the fitted weight the
/// members past the budget are not covered, so the probe stops at the first one and says so.
#[test]
#[ignore]
fn time_call_family() {
    let mut k = 1usize;
    while k <= 64 {
        let src = format!("rec f n = if n <= 0 then 0 else {}", vec!["f (n - 1)"; k].join(" + "));
        let (tree, sites, timed) = std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn(move || {
                let (s, h, frag) = compiled(&move |s: &mut TermStore| source(s, &src));
                let (tree, sites) = (crate::jit::compile::tree_size(&s, h), crate::proof::gate::call_sites(&s, h, &|_| 0, false));
                let covered = tree + crate::proof::gate::CALL_WEIGHT * sites <= MAX_GATE_TREE;
                (tree, sites, covered.then(|| time_gate(&s, h, &frag, 1)))
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(sites, k as u64, "call_sites counts the f applications built");
        let Some((b, c, ok)) = timed else {
            println!("{k} {tree} over the budget of {MAX_GATE_TREE}; stopping");
            break;
        };
        assert!(ok, "k={k} should check");
        println!("{k} {tree} {b:.1} {c:.1}");
        k *= 2;
    }
}

/// `src`'s own (unspecialised) fragment, as `try_compile` makes it: the closures stay in it.
fn uncompiled(src: &str) -> (TermStore, Hash, CompiledFragment) {
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let frag = crate::jit::compile::try_compile(&s, h).expect("compiles");
    (s, h, frag)
}

/// `frag` with `edit` applied to the code of every record at any depth, an `If`'s arms included.
fn rewrite_code(frag: CompiledFragment, edit: &dyn Fn(&mut Vec<Ins>)) -> CompiledFragment {
    use crate::jit::compile::Item;
    fn go(code: &mut Vec<Ins>, edit: &dyn Fn(&mut Vec<Ins>)) {
        for i in code.iter_mut() {
            if let Ins::If(t, e) = i {
                go(t, edit);
                go(e, edit);
            }
        }
        edit(code);
    }
    let mut frag = frag;
    for item in &mut frag.module {
        if let Item::Func { entry, .. } = item {
            go(&mut entry.code, edit);
        }
    }
    frag
}

/// A verdict on `frag` on the checker's stack, with the fragment printed in the failure message.
fn gate_big(s: TermStore, h: Hash, frag: CompiledFragment) -> Verdict {
    big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag))
}

#[test]
fn a_closure_call_beside_a_pap_slot_is_not_covered() {
    use crate::jit::compile::Item;
    let (s0, h0, f0) = compiled(&twice);
    assert_eq!(gate_big(s0, h0, f0), Verdict::Accepted, "twice, before the slot");
    let (s, h, mut frag) = compiled(&twice);
    frag.module.insert(0, Item::Text("(; a partial-application wrapper ;)".into()));
    frag.entry_pos += 1;
    for item in &mut frag.module[1..] {
        if let Item::Func { pos, .. } = item {
            *pos += 1;
        }
    }
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::NotCovered(m) if m.contains("outside what the source reading takes")), "{v:?}");
}

/// `twice` read as a curried module is `NotCovered` (the reading takes positions, a curried module packs stage
/// indices), and so is every census row whose fragment is curried and calls a closure, never `Rejected`.
#[test]
fn a_curried_closure_call_is_not_covered() {
    let (s, h, frag) = compiled(&twice);
    assert!(!frag.curried);
    let curried = CompiledFragment { curried: true, ..frag };
    let v = gate_big(s, h, curried);
    assert!(matches!(&v, Verdict::NotCovered(_)), "{v:?}");
    let (mut curried_rows, mut reading) = (0, 0);
    for (name, s, h) in super::baseline::census() {
        let Some(c) = crate::jit::compile::compile_specialised(&s, h) else { continue };
        if !c.frag.curried {
            continue;
        }
        curried_rows += 1;
        let mut calls = false;
        for r in c.frag.records().iter().flatten() {
            tatic_wasm::machine::visit_ins(&r.code, &mut |i| calls |= matches!(i, Ins::CallIndirect(_)));
        }
        let (s2, h2) = match c.specialised {
            Some((s2, h2)) => (s2, h2),
            None => (s, h),
        };
        let v = gate_big(s2, h2, c.frag);
        assert!(!matches!(v, Verdict::Rejected(..)), "{name}: {v:?}");
        if calls {
            reading += 1;
            assert!(matches!(v, Verdict::NotCovered(_)), "{name}: a curried closure call is {v:?}");
        }
    }
    println!("curried census fragments: {curried_rows}, of which call a closure: {reading}");
    assert!(curried_rows > 0, "no census fragment is curried: `curried == true` is not exercised by a real fragment");
}

/// `call_cycle` runs before `pairing`: a closure that calls closures of its own arity reaches itself through the set.
#[test]
fn a_closure_cycle_is_not_covered() {
    let (s, h, frag) = uncompiled(r"\x. (\f. f 5) (\y. (\g. g 1) (\z. z + 1))");
    let records = frag.records();
    let cycle = tatic_wasm::machine::statement::call_cycle(&records);
    let shown = format!("{:?}", frag.module);
    assert!(cycle.is_some(), "the fragment has no cycle: {shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::NotCovered(m) if m.contains("cycle")), "{v:?} for {shown}");
}

/// A source closure call whose code lost its `call_indirect` pairs no more: its position left the code's callees.
#[test]
fn a_dropped_closure_call_is_rejected_by_pairing() {
    let (s, h, frag) = compiled(&non_tail_closure_carrying_recursion);
    let tail = [
        Ins::Row { name: "local.get", operand: 1 },
        Ins::Row { name: "wrap", operand: 0 },
        Ins::CallIndirect(1),
    ];
    let shown = format!("{:?}", frag.module);
    let hit = std::cell::Cell::new(false);
    let bad = rewrite_code(frag, &|code| {
        if let Some(i) = code.windows(3).position(|w| w == tail) {
            code.splice(i..i + 3, [Ins::Row { name: "add", operand: 0 }]);
            hit.set(true);
        }
    });
    assert!(hit.get(), "no `get $p1; wrap; call_indirect 1` in {shown}");
    let v = gate_big(s, h, bad);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{v:?} for {shown}");
}

/// A `Pointer` record of arity 1 whose body makes an arity-1 closure call: its own position is in the source side's
/// set and `callees` drops it from the code side's, so `pairing` removes it from both.
#[test]
fn a_pointer_record_calling_its_own_arity_pairs() {
    let (s, h, frag) = uncompiled(r"\x. (\f. f (\z. z + 1)) (\y. y 1)");
    let shown = format!("{:?}", frag.module);
    let own = frag.records().iter().flatten().any(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer && r.arity == 1 && r.code.contains(&Ins::CallIndirect(1)));
    assert!(own, "no Pointer record of arity 1 calls arity 1 in {shown}");
    let v = gate_big(s, h, frag);
    assert_eq!(v, Verdict::Accepted, "for {shown}");
}

/// The closure call's cost: `max(1, width)` for the call and the sites of its arguments, its head counted twice when
/// the call is an over-application.
#[test]
fn a_closure_call_costs_its_width_and_its_head_twice() {
    use crate::proof::gate::call_sites;
    let mut s = TermStore::new();
    let h = source(&mut s, r"\f. f 1");
    assert_eq!(call_sites(&s, h, &|_| 3, false), 3);
    assert_eq!(call_sites(&s, h, &|_| 0, false), 1, "max(1, 0)");
    // rec f n = if n <= 0 then n else f ((\a b. if 0 < a then (\c. c) else (\c. c)) n n (n - 1))
    // the entry is `f`'s self-call (1 site) around an over-application: the head `\a b. ..` takes 2 of 3 arguments, the
    // extra argument `n - 1` is one closure call. At width 1:
    //   self-call 1 + [ 2 * (1 + 0 + 0) (head args `n`, `n`: no sites) + max(1, 1) + 0 (extra `n - 1`: none) ] = 1 + 3
    let mut s = TermStore::new();
    let h = tail_recursive_loop_with_if_between_closures_self_call_arg(&mut s);
    assert_eq!(call_sites(&s, h, &|_| 1, false), 4);
}

/// Nested (m6), a k-argument closure call is `2^k - 1` one-argument calls, each `max(1, width(1))`, and its `j`-th
/// argument is lowered `2^(k-j)` times (`lower_wat.rs` lowers a non-`Read` callee twice).
#[test]
fn a_nested_closure_call_costs_its_doubling() {
    use crate::proof::gate::call_sites;
    let mut s = TermStore::new();
    let h = source(&mut s, r"\f. f 1 2");
    assert_eq!(call_sites(&s, h, &|_| 2, true), 3 * 2);
    assert_eq!(call_sites(&s, h, &|_| 2, false), 2);
    // `g 1` is one call, in the first argument: lowered twice
    let h = source(&mut s, r"\f g. f (g 1) 2");
    assert_eq!(call_sites(&s, h, &|_| 1, true), 2 + 3);
    assert_eq!(call_sites(&s, h, &|_| 1, false), 1 + 1);
}

/// `f (.. (f 1 3) ..) 3`, `depth` calls of `f` deep, where `f` returns one of two closures, so every call through its
/// result is a `call_indirect`, with `pads` unused one-argument closures beside it: `3 + pads` closures in every
/// dispatch. Each level lowers the head below it twice, so the body runs 3, 9, 21 dispatches in sequence at depths 1, 2, 3.
fn nested_dispatch_src(depth: usize, pads: usize) -> String {
    let body = (1..depth).fold("f 1 3".to_string(), |b, _| format!("f ({b}) 3"));
    let names: Vec<String> = (1..=pads).map(|i| format!(" d{i}")).collect();
    let values: Vec<String> = (1..=pads).map(|i| format!(r" (\x. x + {})", 500 + i)).collect();
    format!(r"(\f{}. {body}) (\a. if 0 < a then (\b. b + 1) else (\b. b + 2)){}", names.concat(), values.concat())
}

/// Gate work is linear in the number of dispatches a body runs in sequence: every arm of a dispatch ends in the same
/// continuation, and the proof generator (`machine/sim.rs`, `conts`) and the kernel (`check`'s memo) each handle it once.
/// Without either, the work was the product of the dispatches' widths (`width^C` for C in sequence; doc 15, "Unary
/// closure calls nested (2026-11-14)").
#[test]
fn gate_work_is_linear_in_sequenced_dispatches() {
    let rows = [1, 2, 3].map(|d| {
        let src = nested_dispatch_src(d, 5);
        let (s, _, frag) = compiled(&|s: &mut TermStore| source(s, &src));
        assert!(crate::proof::gate::nested(&s, &frag), "the module is unary, so the call is read nested");
        let width = frag.records().iter().flatten().filter(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer).count();
        assert_eq!(width, 8, "every closure is in the dispatch");
        let sites = frag.sources().into_iter().flatten().map(|t| crate::proof::gate::call_sites(&s, t, &|_| 1, true)).sum::<u64>();
        (sites, src)
    });
    assert_eq!(rows.each_ref().map(|r| r.0), [4, 10, 22], "the dispatches in sequence, and the entry's call");
    assert_linear_in("sequenced dispatches", rows);
}

/// `src` compiled with `Dispatch::Fast` forced, whatever the registry picks: the shape the gate must guard against
/// whether or not the compiler ever emits it.
fn forced_fast(src: &str) -> (TermStore, Hash, CompiledFragment) {
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let (mut m, sources) = crate::jit::compile::build(&s, h).expect("builds");
    m.dispatch = crate::jit::ir::Dispatch::Fast;
    let mut frag = crate::jit::lower_wat::lower(&m);
    for item in &mut frag.module {
        if let crate::jit::compile::Item::Func { pos, source, .. } = item {
            *source = if *pos == m.combinators.len() { Some(h) } else { sources[*pos] };
        }
    }
    (s, h, frag)
}

/// A closure called at another arity than the closure it reaches: under `Fast` the code's `call_indirect` traps on the
/// type while the term answers, and both sides of the reading would answer `z` on the empty arity-2 set. The gate
/// reads closures only when every closure call and every `Pointer` record has one arity, so this is `NotCovered`. (The
/// arity-2 closure `\a b. a + b` keeps the module from being unary, so `build` leaves `f 1 2` flat.)
#[test]
fn a_closure_call_at_another_arity_is_not_covered() {
    let (s, h, frag) = forced_fast(r"\x. (\f g. f 1 2 + g 3 4) (\y. if 0 < y then (\z. z) else (\z. z + 1)) (\a b. a + b)");
    let shown = format!("{:?}", frag.module);
    let records = frag.records();
    assert!(!frag.curried, "{shown}");
    assert!(records.iter().flatten().any(|r| r.code.contains(&Ins::CallIndirect(2))), "no call_indirect 2 in {shown}");
    assert!(records.iter().flatten().any(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer && r.arity == 1), "no 1-ary closure in {shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::NotCovered(_)), "{v:?} for {shown}");
}

/// m6: with every closure value at arity 1, `build` nests `f 1 2` as `(f 1) 2` and the gate reads it as nested `Apply`s.
/// The only closure call is at 2 while every closure is at 1, so this also pins `pairing` reading the nested arity.
#[test]
fn a_unary_module_reads_a_two_argument_call_as_nested() {
    let (s, h, frag) = forced_fast(r"\x. (\f. f 1 2) (\y. if 0 < y then (\z. z) else (\z. z + 1))");
    let shown = format!("{:?}", frag.module);
    let records = frag.records();
    assert!(!records.iter().flatten().any(|r| r.code.contains(&Ins::CallIndirect(2))), "a call_indirect 2 in {shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Accepted), "{v:?} for {shown}");
}

/// Past `ir::MAX_NEST` arguments `build` leaves the call flat; under `Fast` it would reach arity-1 closures at 4, so the
/// gate must not read it nested either (`nested` is false), and it is `NotCovered`. At 3 arguments both nest. (End to
/// end the budget also refuses a nested reading at 4, by 15 calls over at least 4 closures, so `nested` is pinned here.)
#[test]
fn a_unary_closure_call_past_max_nest_is_not_covered() {
    use crate::proof::gate::nested;
    let c = r"(\c. if 0 < c then (\d. d) else (\d. d + 1))";
    let b = format!(r"(\b. if 0 < b then {c} else {c})");
    let (s, h, frag) = forced_fast(&format!(r"\x. (\f. f 1 2 3 4) (\a. if 0 < a then {b} else {b})"));
    let shown = format!("{:?}", frag.module);
    assert!(frag.records().iter().flatten().any(|r| r.code.contains(&Ins::CallIndirect(4))), "no call_indirect 4 in {shown}");
    let pointers = frag.records().into_iter().flatten().filter(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer).collect::<Vec<_>>();
    assert!(!pointers.is_empty() && pointers.iter().all(|r| r.arity == 1), "the cap, not a wider record, must refuse the nesting: {shown}");
    assert!(!nested(&s, &frag), "{shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::NotCovered(_)), "{v:?} for {shown}");
    let (s, _, frag) = forced_fast(&format!(r"\x. (\f. f 1 2 3) {b}"));
    assert!(nested(&s, &frag), "{:?}", frag.module);
}

/// Live sites whose closure values are all arity 1, called at 2 or over-applied (C8u): the gate proves them and the JIT
/// installs them, with the interpreter's answers. Before m6 each was `NotCovered`, and C1's flat `Fast` code trapped
/// where the term answers. C4 (a call at 3) nests too, but its 7 calls over 6 closures put it over the gate's budget.
#[test]
fn unary_live_sites_install_with_a_proof() {
    let c4 = r"(\f. f 1 2 3) (\a. if 0 < a then (\b. if 0 < b then (\c. c + 1) else (\c. c)) else (\b. if 0 < b then (\c. c + 2) else (\c. c)))";
    let (s, h, frag) = compiled(&|s: &mut TermStore| source(s, c4));
    assert_eq!(gate_big(s, h, frag), Verdict::NotCovered(format!("over the budget of {MAX_GATE_TREE}")), "C4");
    for (name, src, args) in [
        ("C1", r"(\f. f 1 2) (\a. if 0 < a then (\b. b + 1) else (\b. b - 1))", &[][..]),
        ("C8u", r"(\a. if 0 < a then (\b. if 0 < b then (\c. c + 1) else (\c. c)) else (\b. if 0 < b then (\c. c + 2) else (\c. c))) 1 2 3", &[]),
        ("C7L", r"\x. (\f. f 1 2) (\a. if 0 < a then (\b. b + 1) else (\b. b - 1)) + (\g. g 4) (\z. z)", &[5]),
        ("C6", r"\p. if p < 1000000 then 0 else (\f. f 1 2) (\a. if 0 < a then (\b. b + 1) else (\b. b - 1))", &[5]),
    ] {
        let (s, h, frag) = compiled(&|s: &mut TermStore| source(s, src));
        assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "{name}");
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, args), crate::lang::eval::apply_term(&s, h, args), "{name}");
        assert_eq!(jit.stats.compiled, 1, "{name}: {:?}", jit.stats);
    }
}

/// An ill-typed unary site (an arity-1 closure called at 2): both sides answer `z`, so the gate alone accepts it;
/// installation is safe only because `well_typed` runs first (PARKED e1), and the JIT declines it.
#[test]
fn an_ill_typed_unary_site_is_accepted_by_the_gate_and_declined_by_the_jit() {
    let src = r"(\f. f 1 2) (\a. a + 1)";
    let (s, h, frag) = compiled(&|s: &mut TermStore| source(s, src));
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let mut jit = JitEngine::new();
    let _ = jit.apply(&s, h, &[]);
    assert_eq!((jit.stats.compiled, jit.stats.declined_ill_typed), (0, 1), "{:?}", jit.stats);
}
/// The gate's kernel work (`tatic_kernel::work`, build then check, past the budget) beside `module_cost` for each shape
/// the cost weighs: `doubling(d)` (the budget's anchor, 8192 nodes at 12), the self-call family of `time_call_family`,
/// C4, and closure dispatches by count in sequence and by width. Prints `gate_work <name> ok tree cost build check` per
/// row; the counts are deterministic, so this is the fit's record without a quiet machine (doc 15, "Unary closure calls
/// nested (2026-11-14)", decision z1).
#[test]
#[ignore]
fn gate_work_by_shape() {
    fn row(name: String, mk: Box<dyn Fn(&mut TermStore) -> Hash + Send>) {
        let r = big(move || {
            let (s, h, frag) = compiled(&*mk);
            let (cost, tree) = (crate::proof::gate::module_cost(&s, h, &frag), crate::jit::compile::tree_size(&s, h));
            tatic_kernel::scoped(|| {
                let b0 = tatic_kernel::work();
                let (p, st) = built(&s, h, &frag);
                let b1 = tatic_kernel::work();
                let ok = tatic_wasm::encoding::holds(&p, &st).is_ok();
                (ok, tree, cost, b1 - b0, tatic_kernel::work() - b1)
            })
        });
        println!("gate_work {name} {} {} {} {} {}", r.0, r.1, r.2, r.3, r.4);
    }
    for d in [8u32, 10, 11, 12] {
        row(format!("doubling_{d}"), Box::new(move |s| doubling(s, d)));
    }
    for k in [1usize, 2, 4, 8, 16, 32, 64] {
        let src = format!("rec f n = if n <= 0 then 0 else {}", vec!["f (n - 1)"; k].join(" + "));
        row(format!("self_calls_{k}"), Box::new(move |s| source(s, &src)));
    }
    // self-calls with a straight-line tail after them (`PARKED.md`, "A call budget that bounds gate time")
    for (k, m) in [(16usize, 1920usize), (8, 3000)] {
        let src = format!("rec f n = if n <= 0 then 0 else {} + {}", vec!["f (n - 1)"; k].join(" + "), vec!["n"; m].join(" + "));
        row(format!("self_calls_{k}_tail_{m}"), Box::new(move |s| source(s, &src)));
    }
    let c4 = r"(\f. f 1 2 3) (\a. if 0 < a then (\b. if 0 < b then (\c. c + 1) else (\c. c)) else (\b. if 0 < b then (\c. c + 2) else (\c. c)))";
    row("c4".into(), Box::new(move |s| source(s, c4)));
    for d in [1usize, 2, 3] {
        row(format!("depth_{d}_width_8"), Box::new(move |s| source(s, &nested_dispatch_src(d, 5))));
    }
    for w in [4usize, 8, 16, 32, 64] {
        row(format!("depth_1_width_{w}"), Box::new(move |s| source(s, &nested_dispatch_src(1, w - 3))));
    }
}
