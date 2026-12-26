//! The gate (`gate`): the covered terms' emitted bodies are `Accepted`, mutated bodies `Rejected` (spec Goal 2),
//! and what the source reading does not take is `NotCovered`.

use crate::testing::op;
use tatic_wasm::machine::Ins;

use crate::jit::compile::{compile_specialised, CompiledFragment};
use crate::lang::term::{Hash, TermStore};
use crate::jit::JitEngine;
use crate::gate::{build, gate, Layer, Verdict, MAX_GATE_WORK};
use crate::support::samples::{
    a_capturing_closure_call, a_pap_capturing, capturing_closure_loop, factorial, fib, inc, partial_application_loop,
    redundant_arithmetic_recursion, source, straight_line,
    non_tail_closure_carrying_recursion,
    tail_recursive_loop_with_pap_producing_root_self_call_arg,
};
use crate::testing::ins_mutate::{body_pos, with_record};
use crate::testing::test_corpus::doubling;

/// The term the gate sees (the one the pipeline compiled, `applied(h, n)` at the count `h` writes, or a rewrite of it)
/// and its compiled fragment.
pub(super) fn compiled(build: &dyn Fn(&mut TermStore) -> Hash) -> (TermStore, Hash, CompiledFragment) {
    let mut s = TermStore::new();
    let h = build(&mut s);
    let n = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
    let c = compile_specialised(&s, h, n).expect("compiles");
    (c.term.0, c.term.1, c.frag)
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
    table.push(("a - b", Box::new(|s: &mut TermStore| source(s, "(lam (a b) (sub a b))")), 2));
    table.push(("third", Box::new(|s: &mut TermStore| source(s, "(lam (a b c) c)")), 3));
    // at the tree bound: 2^13 nodes
    table.push(("doubling_12", Box::new(|s: &mut TermStore| doubling(s, 12)), 1));
    table.push((
        "a + MIN",
        Box::new(|s: &mut TermStore| {
            let (a, m) = (s.var(0), s.lit(i64::MIN));
            let e = s.prim(op("add"), a, m);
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
        e = format!("(if (eq a {k}) {} {e})", k + 7);
    }
    format!("(lam (a) {e})")
}

/// `\a b. a % (b % (a % .. b))` at depth `d`: every `%` holds the rest of the chain as its divisor.
fn right_mod_chain(d: usize) -> String {
    let mut e = "b".to_string();
    for k in 0..d {
        e = format!("(mod {} {e})", if k % 2 == 0 { "a" } else { "b" });
    }
    format!("(lam (a b) {e})")
}

/// `\a b. ((b % a) % b) % ..` at depth `d`: every `%` holds the rest of the chain as its dividend.
fn left_mod_chain(d: usize) -> String {
    let mut e = "b".to_string();
    for k in 0..d {
        e = format!("(mod {e} {})", if k % 2 == 0 { "a" } else { "b" });
    }
    format!("(lam (a b) {e})")
}

/// `src` at depths 16, 32, 64 is accepted, and its check and build work (`tatic_kernel::work`) each grow under 2.2x per
/// doubling of depth.
fn assert_linear(name: &str, src: fn(usize) -> String) {
    assert_linear_in(name, compiled, [16, 32, 64].map(|d| (d as u64, src(d))));
}

/// A way to a term's fragment: `compiled` (what the pipeline installs) or `unspecialised` (the source's own).
type Subject = fn(&dyn Fn(&mut TermStore) -> Hash) -> (TermStore, Hash, CompiledFragment);

/// Each `(size, source)` row, compiled by `subject`, is accepted, and its check and build work grow under 1.1 times the
/// growth of its size from the row before, asserted as each row is measured, so a superlinear walk fails at the first
/// row it breaks.
fn assert_linear_in<const R: usize>(name: &str, subject: Subject, rows: [(u64, String); R]) {
    let mut w: Vec<(u64, bool, u64, u64)> = vec![];
    for (n, src) in rows {
        let (ok, check, build) = big(move || {
            let (s, h, frag) = subject(&move |s: &mut TermStore| crate::support::samples::source(s, &src));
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

/// `(proof, statement)` for a fragment term and its emitted body, built apart from the check and outside the gate's
/// work cap, so the measurements can see work beyond it.
pub(super) fn built(s: &TermStore, h: Hash, frag: &CompiledFragment) -> (tatic_kernel::Expr, tatic_kernel::Expr) {
    let (st, p) = build(tatic_wasm::wasm::table(), s, h, frag).expect("a covered term with a well-formed body");
    (p.expect("the generator proves a fragment term"), st)
}

/// `(accepted, build work, check work)` for one uncapped gate run in its own region: the counts `MAX_GATE_WORK` bounds.
pub(super) fn gate_work(s: &TermStore, h: Hash, frag: &CompiledFragment) -> (bool, u64, u64) {
    tatic_kernel::scoped(|| {
        let b0 = tatic_kernel::work();
        let (p, st) = built(s, h, frag);
        let b1 = tatic_kernel::work();
        let ok = tatic_wasm::encoding::holds(&p, &st).is_ok();
        (ok, b1 - b0, tatic_kernel::work() - b1)
    })
}

/// Compares the work lines `got` with `crates/tatic/tests/golden/<name>.txt`, or writes them there under
/// `UPDATE_GOLDEN=1`, as the WAT goldens are recorded. The counts are deterministic and the same in debug and release,
/// so any change, a gain included, fails here and lands as a reviewed diff (decision u1).
pub(super) fn check_work_golden(name: &str, got: &str) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("golden").join(format!("{name}.txt"));
    if std::env::var_os("UPDATE_GOLDEN").is_some() {
        std::fs::write(&path, got).unwrap();
        return;
    }
    let want = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}; run with UPDATE_GOLDEN=1 to record it", path.display()));
    let want = want.replace("\r\n", "\n");
    let (w, g): (Vec<&str>, Vec<&str>) = (want.lines().collect(), got.lines().collect());
    let moved: Vec<String> = (0..w.len().max(g.len()))
        .filter(|&i| w.get(i) != g.get(i))
        .map(|i| format!("  was {}\n  now {}", w.get(i).unwrap_or(&"(none)"), g.get(i).unwrap_or(&"(none)")))
        .collect();
    assert!(moved.is_empty(), "{name}: gate work moved; review, then rerun with UPDATE_GOLDEN=1:\n{}", moved.join("\n"));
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

/// Section 8's measurements: `inc`, `doubling(d)` up to the anchor (d = 12, `MAX_GATE_WORK`'s), and `Mul`. Prints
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
        ("mul a b", "(lam (a b) (mul a b))"),
        ("mul in an arm", "(lam (a b) (if (lt a b) (mul a b) a))"),
        // a product of symbolic products, shared and not
        ("mul square shared", "(lam (a b) (mul (mul a b) (mul a b)))"),
        ("mul square", "(lam (a b) (mul (mul a b) (mul b a)))"),
    ]
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .into();
    // a chain of k products, each operand already symbolic
    muls.extend((2..=8).map(|k| (format!("mul chain {k}"), format!("(lam (a b) {}a{})", "(mul ".repeat(k), " b)".repeat(k)))));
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

/// T13 step 3, T14 step 3: `name work build_ms check_ms` for the Goal 1 and Goal 2 targets, the five, `doubling(12)` and the held-out terms,
/// each best of 3 on a `CHECK_STACK` thread; `work` is the gate's kernel work, build and check (`MAX_GATE_WORK`). Run
/// timed, from a copied exe.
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
        ("twice_inc_n", Box::new(crate::testing::test_corpus::twice_inc_n)),
        ("let_bound_factorial_10", Box::new(crate::testing::test_corpus::let_bound_factorial_10)),
        ("tail_recursive_loop_with_pap_producing_root_self_call_arg", Box::new(tail_recursive_loop_with_pap_producing_root_self_call_arg)),
    ];
    for (name, b) in rows {
        let (work, bm, cm, ok) = big(move || {
            let (s, h, frag) = compiled(&*b);
            let (_, bw, cw) = gate_work(&s, h, &frag);
            let (bm, cm, ok) = time_gate(&s, h, &frag, 3);
            (bw + cw, bm, cm, ok)
        });
        assert!(ok, "{name} should check");
        assert!(work <= MAX_GATE_WORK, "{name}: work {work} is over the budget");
        println!("{name} {work} {bm:.1} {cm:.1}");
    }
}

/// `doubling(12)` (the work cap's anchor) on a default-size 2 MB thread. Alone, since an overflow aborts the exe.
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
        let (got, want) = (jit.apply(s, h, args), crate::lang::eval::apply_term(s, h, args));
        // a failure is a failure whichever kind the two report (the JIT traps where the evaluator says DivisionError)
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
        ("a % b in a condition", Box::new(|s: &mut TermStore| source(s, "(lam (a b) (if (eq (mod a b) 0) a b))"))),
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
    let b = |s: &mut TermStore| source(s, "(rec f (a b) (if (le a 0) b (f b (sub a 1))))");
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
        let c = s.prim(op("le"), n, zero);
        let (min, m1) = (s.lit(i64::MIN), s.lit(-1));
        let (a1, a2) = (s.prim(op("add"), n, min), s.prim(op("add"), acc, m1));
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
    let b = |s: &mut TermStore| source(s, "(rec f (n) (if (le n 0) 1 (if (lt (f (sub n 1)) 5) (add (f (sub n 1)) 1) 0)))");
    let (s, h, frag) = compiled(&b);
    assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = b(&mut s);
    applies_like_eval(&s, h, &[&[3], &[0], &[6]]);
}

/// Review Focus 4: a tail call whose argument holds a non-tail call.
#[test]
fn gate_accepts_mixed_tail_and_non_tail_calls() {
    let b = |s: &mut TermStore| source(s, "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (add acc (f (sub n 1) 0)))))");
    let (s, h, frag) = compiled(&b);
    assert_eq!(big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag)), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = b(&mut s);
    applies_like_eval(&s, h, &[&[4, 1], &[0, 3]]);
}

/// A record reached through an environment pointer (a bare-value combinator, its env word in slot 0, printed local 0
/// as an `i32`) is a covered shape.
#[test]
fn a_pointer_record_passes_the_shape_check() {
    let get1 = Ins::get(1);
    let e = tatic_wasm::machine::Entry { width: 2, env: tatic_wasm::machine::EnvAccess::Pointer, code: vec![get1] };
    assert_eq!(tatic_wasm::machine::shape_check(tatic_wasm::wasm::table(), &[Some(&e)], &[]), Ok(()));
}

#[test]
fn covered_code_with_an_unreadable_line_or_ill_formed_is_rejected_and_not_installed() {
    let (s, h, frag) = compiled(&factorial);
    let p = body_pos(&frag);
    let code = frag.records()[p].expect("the body's record").code.clone();
    let unreadable = [code.clone(), vec![Ins::row("nop")]].concat();
    // the first, not the last: without its last instruction, the `if`, the body is well formed (it returns the
    // comparison's word)
    let short = code[1..].to_vec();
    for (what, bad) in [("an unknown row", unreadable), ("the first instruction dropped", short)] {
        let f = with_record(compiled(&factorial).2, p, |e| tatic_wasm::machine::Entry { code: bad, ..e });
        let v = gate(tatic_wasm::wasm::table(), &s, h, &f);
        assert!(matches!(v, Verdict::Rejected(Layer::Shape, _)), "{what}: {v:?}");
        assert!(JitEngine::prove_install(&s, h, &f, crate::verify::typing::well_typed(&s, h, f.arity).unwrap()).is_err(), "{what} was installed");
    }
}

/// `/` is a partial row (`div`, domain: `y` not 0 and the pair not `(MIN, -1)`) guarded on both sides, like `%`: a quotient
/// term, one dividing by the literal 0 (always out of the domain) and one in a condition are `Accepted`, and the JIT agrees
/// with the evaluator at the domain's edges (both fail at `y = 0` and at `(MIN, -1)`).
#[test]
fn div_is_accepted_and_agrees_with_eval_at_the_domains_edges() {
    let cases: [(&str, &str, usize); 3] = [
        ("a / b", "(lam (a b) (div a b))", 2),
        ("a / 0", "(lam (a) (div a 0))", 1),
        ("a / b in a condition", "(lam (a b) (if (eq (div a b) 3) a b))", 2),
    ];
    let edges = [i64::MIN, i64::MIN + 1, -7, -1, 0, 1, 2, 7, i64::MAX];
    for (name, text, arity) in cases {
        let v = big(move || {
            let (s, h, frag) = compiled(&|s: &mut TermStore| source(s, text));
            gate(tatic_wasm::wasm::table(), &s, h, &frag)
        });
        assert_eq!(v, Verdict::Accepted, "{name}");
        let mut s = TermStore::new();
        let h = source(&mut s, text);
        let args: Vec<Vec<i64>> =
            if arity == 1 { edges.iter().map(|&x| vec![x]).collect() } else { edges.iter().flat_map(|&x| edges.iter().map(move |&y| vec![x, y])).collect() };
        applies_like_eval(&s, h, &args.iter().map(Vec::as_slice).collect::<Vec<_>>());
    }
}

/// Past `MAX_GATE_WORK` the gate stops and the term is `NotCovered`, so it is not installed: `doubling(13)` (about twice
/// the anchor's work), and 16 self-calls before a 1920-term tail, which the per-site weight the cap replaced admitted
/// at 3.5 times the anchor's work (decision e1).
#[test]
fn a_term_over_the_budget_is_not_covered() {
    let tail = self_calls_src(16, 1920);
    type Build = Box<dyn Fn(&mut TermStore) -> Hash + Send>;
    let rows: [(&str, Build); 2] = [("doubling_13", Box::new(|s| doubling(s, 13))), ("self_calls_16_tail_1920", Box::new(move |s| source(s, &tail)))];
    for (name, b) in rows {
        let (ok, work, v, same_after) = big(move || {
            let (s, h, frag) = compiled(&*b);
            let first = gate_work(&s, h, &frag);
            let v = gate(tatic_wasm::wasm::table(), &s, h, &frag);
            (first.0, first.1 + first.2, v, gate_work(&s, h, &frag) == first)
        });
        assert!(ok && work > MAX_GATE_WORK, "{name}: a proof the kernel accepts, over the budget ({work})");
        assert_eq!(v, Verdict::NotCovered(format!("over the work budget of {MAX_GATE_WORK}")), "{name}");
        assert!(same_after, "{name}: a run after the stop counts the same work as one before it");
    }
    let mut s = TermStore::new();
    let h = doubling(&mut s, 13);
    applies_like_eval(&s, h, &[&[3]]);
}

/// An `If` outside tail position is read: in a condition's comparison, before a call's continuation in an arm, in a
/// self call's argument, and nested in another non-tail `If`'s arm. The JIT agrees with eval on each.
#[test]
fn non_tail_ifs_are_read() {
    let texts = [
        "(lam (a b) (if (lt (if (lt a b) a b) 1) 1 0))",
        "(rec f (n) (add 1 (if (le n 0) 0 (f (sub n 1)))))",
        "(rec f (n) (if (le n 0) 0 (f (if (lt n 5) (sub n 1) (sub n 2)))))",
        "(lam (a b) (add 1 (if (lt a b) (mul 2 (if (lt b a) a b)) b)))",
    ];
    for text in texts {
        big(move || {
            let mut s = TermStore::new();
            let h = source(&mut s, text);
            let frag = crate::jit::compile::try_compile(&s, h).expect(text);
            assert_eq!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::Accepted, "{text}");
            // arguments that run every reachable arm: both orders and a tie for two, both sides of 0 and 5 for one
            match crate::jit::shape::peel(&s, h).map_or(0, |p| p.0) {
                2 => applies_like_eval(&s, h, &[&vec![-3, 2], &vec![2, -3], &vec![5, 5]]),
                1 => applies_like_eval(&s, h, &[&vec![0], &vec![3], &vec![7]]),
                n => panic!("{text}: arity {n}"),
            }
        });
    }
}

/// k `If`s summed as operands, `a` and `b` swapping places every other `If`.
fn seq(k: usize) -> String {
    let terms: Vec<String> = (1..=k)
        .map(|i| if i % 2 == 1 { format!("(if (lt a b) (add a {i}) (sub b {i}))") } else { format!("(if (lt a b) (add b {i}) (sub a {i}))") })
        .collect();
    format!("(lam (a b) {})", left_sum(&terms))
}

/// The sum of `terms`, in order, as left-nested `add`s: `(add (add t1 t2) t3)`.
pub(super) fn left_sum<S: AsRef<str>>(terms: &[S]) -> String {
    assert!(!terms.is_empty(), "left_sum of no terms");
    let mut e = "(add ".repeat(terms.len() - 1);
    e.push_str(terms[0].as_ref());
    for t in &terms[1..] {
        e.push(' ');
        e.push_str(t.as_ref());
        e.push(')');
    }
    e
}

/// `rec f n = if n <= 0 then 0 else f (n - 1) + .. + n + ..`: `k` self-calls, then `m` `n`s, summed left to right.
fn self_calls_src(k: usize, m: usize) -> String {
    let mut terms = vec!["(f (sub n 1))"; k];
    terms.extend(vec!["n"; m]);
    format!("(rec f (n) (if (le n 0) 0 {}))", left_sum(&terms))
}

/// Each sequential non-tail `If` copies the continuation after it into both arms, so the work doubles per `If`: 9 are
/// `Accepted` (0.46 of the cap), 11 are over it (doc 15, "A non-tail If in the source reading: a spike").
#[test]
fn sequential_non_tail_ifs_meet_the_work_cap() {
    for (k, want) in [(9, Verdict::Accepted), (11, Verdict::NotCovered(format!("over the work budget of {MAX_GATE_WORK}")))] {
        let v = big(move || {
            let mut s = TermStore::new();
            let h = source(&mut s, &seq(k));
            let frag = crate::jit::compile::try_compile(&s, h).unwrap();
            gate(tatic_wasm::wasm::table(), &s, h, &frag)
        });
        assert_eq!(v, want, "k={k}");
    }
}

/// Compiled from the source, not through the pipeline: the fold turns `(add 3 4)` into the literal 7, which would leave
/// the operator's gate row unexercised (spec, Testing 6, rule (b)).
#[test]
fn a_closed_straight_line_term_takes_the_gate() {
    let (s, h, frag) = uncompiled("(add 3 4)");
    assert_eq!(frag.arity, 0);
    assert_eq!(gate(tatic_wasm::wasm::table(), &s, h, &frag), Verdict::Accepted);
}

#[test]
fn extra_calls_in_covered_code_are_rejected_not_uncovered() {
    let (s, h, frag) = compiled(&factorial);
    let p = body_pos(&frag);
    let code = frag.records()[p].expect("the body's record").code.clone();
    let calls = vec![Ins::Call(p); 64];
    let appended = [code.clone(), calls.clone()].concat();
    let inserted = [&code[..code.len() - 1], &calls[..], &code[code.len() - 1..]].concat();
    for (what, bad) in [("appended", appended), ("inserted", inserted)] {
        let f = with_record(compiled(&factorial).2, p, |e| tatic_wasm::machine::Entry { code: bad, ..e });
        let v = gate(tatic_wasm::wasm::table(), &s, h, &f);
        assert!(matches!(v, Verdict::Rejected(..)), "{what}: {v:?}");
        assert!(JitEngine::prove_install(&s, h, &f, crate::verify::typing::well_typed(&s, h, f.arity).unwrap()).is_err(), "{what} was installed");
    }
}

/// The built term's own (unspecialised) fragment, as `try_compile` makes it: the closures stay in it.
pub(super) fn unspecialised(build: &dyn Fn(&mut TermStore) -> Hash) -> (TermStore, Hash, CompiledFragment) {
    let mut s = TermStore::new();
    let h = build(&mut s);
    let frag = crate::jit::compile::try_compile(&s, h).expect("compiles");
    (s, h, frag)
}

/// `unspecialised` for a source text.
pub(super) fn uncompiled(src: &str) -> (TermStore, Hash, CompiledFragment) {
    unspecialised(&|s| source(s, src))
}

/// `frag` with `edit` applied to the code of every record at any depth, an `If`'s arms included.
pub(super) fn rewrite_code(frag: CompiledFragment, edit: &dyn Fn(&mut Vec<Ins>)) -> CompiledFragment {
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
pub(super) fn gate_big(s: TermStore, h: Hash, frag: CompiledFragment) -> Verdict {
    big(move || gate(tatic_wasm::wasm::table(), &s, h, &frag))
}

/// A source closure call whose code lost its `call_indirect` pairs no more: its position left the code's callees.
#[test]
fn a_dropped_closure_call_is_rejected_by_pairing() {
    let (s, h, frag) = compiled(&non_tail_closure_carrying_recursion);
    // the head is held in a scratch slot (D6): the call reads it back as `local.get S; wrap; call_indirect $tK`
    let is_tail = |w: &[Ins]| matches!(w, [Ins::Row { name: "local.get", .. }, Ins::Row { name: "wrap", .. }, Ins::CallIndirect(_)]);
    let shown = format!("{:?}", frag.module);
    let hit = std::cell::Cell::new(false);
    let bad = rewrite_code(frag, &|code| {
        if let Some(i) = code.windows(3).position(is_tail) {
            code.splice(i..i + 3, [Ins::row("add")]);
            hit.set(true);
        }
    });
    assert!(hit.get(), "no `local.get S; wrap; call_indirect $tK` in {shown}");
    let v = gate_big(s, h, bad);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{v:?} for {shown}");
}

/// A record whose body makes a closure call whose class holds its own position (`f f x`: `f` is handed itself and calls
/// it) guards the call: the test and a jump back (a tail call) ahead of a `call_indirect` whose table is the class less
/// the owner, which `pairing` wants. The class's own table in its place is refused.
#[test]
fn a_record_calling_its_own_class_is_guarded_and_pairs() {
    let src = "(lam (x) (let (f (lam (g y) (if (lt y 1) 0 (g g (sub y 1))))) (f f x)))";
    let (s, h, frag) = uncompiled(src);
    let shown = format!("{:?}", frag.module);
    let site = frag.records().iter().enumerate().find_map(|(p, r)| {
        let (mut back, mut table) = (false, None);
        tatic_wasm::machine::visit_ins(&(*r)?.code, &mut |i| match i {
            Ins::Br => back = true,
            Ins::CallIndirect(t) => table = Some(*t),
            _ => {}
        });
        back.then_some((p, table?))
    });
    let (p, t) = site.unwrap_or_else(|| panic!("no record jumps back ahead of a closure call in {shown}"));
    assert!(!frag.tables[t].members.contains(&p), "table {t} holds its guarded owner {p} in {shown}");
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted, "for {shown}");
    let (s, h, mut frag) = uncompiled(src);
    frag.tables[t].members.push(p);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{v:?} for {shown}");
}

/// `f (.. (f 1 3) ..) 3`, `depth` calls of `f` deep, where `f` returns one of two closures, so every call through its
/// result is a `call_indirect`, with `pads` unused one-argument closures beside it: `3 + pads` closures in every
/// dispatch. Each level lowers the head below it twice, so the body runs 3, 9, 21 dispatches in sequence at depths 1, 2, 3.
fn nested_dispatch_src(depth: usize, pads: usize) -> String {
    let body = (1..depth).fold("(f 1 3)".to_string(), |b, _| format!("(f {b} 3)"));
    let names: Vec<String> = (1..=pads).map(|i| format!(" d{i}")).collect();
    let values: Vec<String> = (1..=pads).map(|i| format!(" (lam (x) (add x {}))", 500 + i)).collect();
    format!("((lam (f{}) {body}) (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (add b 2)))){})", names.concat(), values.concat())
}

/// Gate work is linear in the number of dispatches a body runs in sequence: every arm of a dispatch ends in the same
/// continuation, and the proof generator (`machine/sim.rs`, `conts`) and the kernel (`check`'s memo) each handle it once.
/// Without either, the work was the product of the dispatches' widths (`width^C` for C in sequence; doc 15, "Unary
/// closure calls nested (2026-11-14)").
#[test]
fn gate_work_is_linear_in_sequenced_dispatches() {
    let rows = [1, 2, 3].map(|d| {
        let src = nested_dispatch_src(d, 5);
        // the source's own fragment: the specialiser distributes these calls into `f`'s arms and no dispatch is left
        let (s, h, frag) = unspecialised(&|s: &mut TermStore| source(s, &src));
        assert!(nests(&s, h), "every closure takes one argument, so each call is read nested");
        let width = frag.records().iter().flatten().filter(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer).count();
        assert_eq!(width, 8, "every closure is in the dispatch");
        let mut calls = 0u64;
        frag.records().iter().flatten().for_each(|r| tatic_wasm::machine::visit_ins(&r.code, &mut |i| calls += matches!(i, Ins::Call(_) | Ins::CallIndirect(_)) as u64));
        (calls, src)
    });
    assert_eq!(rows.each_ref().map(|r| r.0), [3, 5, 7], "the dispatches in sequence, and the entry's call");
    assert_linear_in("sequenced dispatches", unspecialised, rows);
}

/// `src` built and lowered without translation validation, its sources filled in as `try_compile` fills them.
fn lowered(src: &str) -> (TermStore, Hash, CompiledFragment) {
    lowered_with(src, checked)
}

/// A module as `lowered_with` takes it from its builder: the IR, the combinators' source terms and the classes of each
/// position's closure calls.
pub(super) type Built = (crate::jit::ir::Module, Vec<Option<Hash>>, Vec<Vec<tatic_wasm::machine::Dispatch>>);

/// `compile::build`, with the gate's classes as the sites.
pub(super) fn checked(s: &TermStore, h: Hash) -> Option<Built> {
    crate::jit::compile::build(s, h).ok().map(|(m, sources, reach)| (m, sources, reach.sites))
}

/// `build_unchecked` at the gate's positions with the classes of the width rule (`testing::width_reach::by_width`): a
/// module whose closure calls may reach another width, which the gate's reading declines.
pub(super) fn unchecked(s: &TermStore, h: Hash) -> Option<Built> {
    let positions = crate::gate::reach::positions(s, h).ok()?;
    let (m, sources) = crate::jit::compile::build_unchecked(s, h, &positions, &[]).ok()?;
    let sites = crate::testing::width_reach::by_width(&m);
    Some((m, sources, sites))
}

/// `src` lowered from `builder`'s module without translation validation, its sources filled in as `try_compile` fills them.
pub(super) fn lowered_with(src: &str, builder: fn(&TermStore, Hash) -> Option<Built>) -> (TermStore, Hash, CompiledFragment) {
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let (m, sources, sites) = builder(&s, h).expect("builds");
    let mut frag = crate::jit::lower_wat::lower(&m, &sites).expect("a class for every closure call");
    for item in &mut frag.module {
        if let crate::jit::compile::Item::Func { pos, source, .. } = item {
            *source = if *pos == m.combinators.len() { Some(h) } else { sources[*pos] };
        }
    }
    (s, h, frag)
}

/// Whether the gate reads every closure call of the module nested (`Reach::nested`); false too when it cannot read the term.
pub(super) fn nests(s: &TermStore, h: Hash) -> bool {
    crate::gate::reach::closures(s, h).is_ok_and(|r| r.nested.iter().flatten().all(|&n| n))
}

/// m6: with every closure value at arity 1, `build` nests `f 1 2` as `(f 1) 2` and the gate reads it as nested `Apply`s.
/// The only closure call is at 2 while every closure is at 1, so this also pins `pairing` reading the nested arity.
#[test]
fn a_unary_module_reads_a_two_argument_call_as_nested() {
    let (s, h, frag) = lowered("(lam (x) (let (f (lam (y) (if (lt 0 y) (lam (z) z) (lam (z) (add z 1))))) (f 1 2)))");
    let shown = format!("{:?}", frag.module);
    assert!(!frag.tables.is_empty() && frag.tables.iter().all(|d| d.width != 3), "a table of width 3 (or none) in {shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Accepted), "{v:?} for {shown}");
}

/// With the head lowered once there is no `2^k - 1` doubling to cap: a four-argument call of one-argument closures nests
/// like a three-argument one (`nested`), and is `Accepted`. (`nested` is pinned directly: the verdict alone does not say
/// which reading gave it.)
#[test]
fn a_unary_four_argument_closure_call_nests() {
    let c = "(lam (c) (if (lt 0 c) (lam (d) d) (lam (d) (add d 1))))";
    let b = format!("(lam (b) (if (lt 0 b) {c} {c}))");
    let (s, h, frag) = lowered(&format!("(lam (x) (let (f (lam (a) (if (lt 0 a) {b} {b}))) (f 1 2 3 4)))"));
    let shown = format!("{:?}", frag.module);
    assert!(!frag.tables.is_empty() && frag.tables.iter().all(|d| d.width != 5), "a table of width 5 (or none) in {shown}");
    let pointers = frag.records().into_iter().flatten().filter(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer).collect::<Vec<_>>();
    assert!(!pointers.is_empty() && pointers.iter().all(|r| r.width == 2), "{shown}");
    assert!(nests(&s, h), "{shown}");
    let v = gate_big(s, h, frag);
    assert_eq!(v, Verdict::Accepted, "{shown}");
}

/// Live sites whose closure values are all arity 1, called at 2 or over-applied (C8u): the gate proves them and the JIT
/// installs them, with the interpreter's answers. Before m6 each was `NotCovered`, and C1's flat `Fast` code trapped
/// where the term answers. C4 (a call at 3) nests too; the per-site weight refused it at under half the anchor's work,
/// and the work cap takes it (decision e1).
#[test]
fn unary_live_sites_install_with_a_proof() {
    for (name, src, args) in [
        ("C4", "(let (f (lam (a) (if (lt 0 a) (lam (b) (if (lt 0 b) (lam (c) (add c 1)) (lam (c) c))) (lam (b) (if (lt 0 b) (lam (c) (add c 2)) (lam (c) c)))))) (f 1 2 3))", &[][..]),
        ("C1", "(let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (f 1 2))", &[][..]),
        ("C8u", "((let (a 1) (if (lt 0 a) (lam (b) (if (lt 0 b) (lam (c) (add c 1)) (lam (c) c))) (lam (b) (if (lt 0 b) (lam (c) (add c 2)) (lam (c) c))))) 2 3)", &[]),
        ("C7L", "(lam (x) (add (let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (f 1 2)) (let (g (lam (z) z)) (g 4))))", &[5]),
        ("C6", "(lam (p) (if (lt p 1000000) 0 (let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (f 1 2))))", &[5]),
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
    let src = "(let (f (lam (a) (add a 1))) (f 1 2))";
    let (s, h, frag) = compiled(&|s: &mut TermStore| source(s, src));
    assert_eq!(gate_big(s, h, frag), Verdict::Accepted);
    let mut s = TermStore::new();
    let h = source(&mut s, src);
    let mut jit = JitEngine::new();
    let _ = jit.apply(&s, h, &[]);
    assert_eq!((jit.stats.compiled, jit.stats.declined_ill_typed), (0, 1), "{:?}", jit.stats);
}
/// The gate's kernel work (`tatic_kernel::work`, build then check, uncapped) for shapes whose work grows past linear in
/// their size: `doubling(d)` (`MAX_GATE_WORK`'s anchor at 12), self-calls, self-calls before a tail, C4, and closure
/// dispatches by count in sequence and by width. Prints `gate_work <name> ok tree build check` per row and checks the
/// lines against the golden `gate_work_shape.txt` (`check_work_golden`); the counts are deterministic, so this is the
/// record without a quiet machine (doc 15, "Unary closure calls nested (2026-11-14)").
#[test]
fn gate_work_by_shape() {
    let mut out = String::new();
    let mut row = |name: String, mk: Box<dyn Fn(&mut TermStore) -> Hash + Send>| {
        let r = big(move || {
            // the source's own fragment, so a shape stays the one its row names (the specialiser removes the dispatches)
            let (s, h, frag) = unspecialised(&*mk);
            let (ok, b, c) = gate_work(&s, h, &frag);
            (ok, crate::jit::compile::tree_size(&s, h), b, c)
        });
        let line = format!("gate_work {name} {} {} {} {}", r.0, r.1, r.2, r.3);
        println!("{line}");
        // so that `UPDATE_GOLDEN=1` never records a rejected row
        assert!(r.0, "{name}: the proof does not check");
        out += &line;
        out += "\n";
    };
    for d in [8u32, 10, 11, 12] {
        row(format!("doubling_{d}"), Box::new(move |s| doubling(s, d)));
    }
    for k in [1usize, 2, 4, 8, 16, 32, 64] {
        let src = self_calls_src(k, 0);
        row(format!("self_calls_{k}"), Box::new(move |s| source(s, &src)));
    }
    // self-calls with a straight-line tail after them (`docs/tier-cycle/`, "Unary closure calls nested (2026-11-14)")
    for (k, m) in [(16usize, 1920usize), (8, 3000)] {
        let src = self_calls_src(k, m);
        row(format!("self_calls_{k}_tail_{m}"), Box::new(move |s| source(s, &src)));
    }
    let c4 = "(let (f (lam (a) (if (lt 0 a) (lam (b) (if (lt 0 b) (lam (c) (add c 1)) (lam (c) c))) (lam (b) (if (lt 0 b) (lam (c) (add c 2)) (lam (c) c)))))) (f 1 2 3))";
    row("c4".into(), Box::new(move |s| source(s, c4)));
    for d in [1usize, 2, 3] {
        row(format!("depth_{d}_width_8"), Box::new(move |s| source(s, &nested_dispatch_src(d, 5))));
    }
    // width 8 at depth 1 is the depth series' first row
    for w in [4usize, 16, 32, 64] {
        row(format!("depth_1_width_{w}"), Box::new(move |s| source(s, &nested_dispatch_src(1, w - 3))));
    }
    check_work_golden("gate_work_shape", &out);
}
