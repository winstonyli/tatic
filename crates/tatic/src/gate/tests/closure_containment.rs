//! The reading's containment check (`testing/closure_trace.rs`): every closure call the interpreter makes on a term enters
//! a lambda in its site's class. The fixtures are the census rows and the gate's shapes; the census replay is `#[ignore]`d
//! like `replay.rs`'s (`TATIC_TRACE_IN=<census.tsv> [TATIC_TRACE_FUEL=<steps>] cargo test -p tatic --lib -j 4 --
//! --ignored census_containment`, through `run.ps1`).

use super::baseline::census;
use super::gate_shapes::SHAPES;
use crate::lang::term::{Hash, TermStore};
use crate::gate::reach::closures;
use crate::testing::closure_trace::{check, grid, inputs, Checked};

/// The arguments a term is run on: the values the fixtures branch on (`1000` is the guard most of them test).
const VALS: [i64; 5] = [0, 1, 3, 7, 1000];

/// Closures that move between slots only through a call through a head (an unknown call): the census and the shapes pass
/// them mostly through known calls, which the walk joins without the fixpoint. Each is read, flat or nested, and calls
/// a closure that reached its site by an argument join (`Slots::solve`) or by a result join.
const FLOWS: &[(&str, &str)] = &[
    ("argument-through-an-unknown-call", "(lam (n) (let (app (lam (f x) (f x))) (app (lam (y) (add y n)) n)))"),
    ("argument-through-two-unknown-calls", "(lam (n) (let (app (lam (f x) (f x))) (let (twice (lam (g y) (app g (app g y)))) (twice (lam (z) (add z n)) n))))"),
    ("if-of-closures-through-an-unknown-call", "(lam (n) (let (app (lam (f x) (f x))) (app (if (eq n 1000) (lam (y) (add y 1)) (lam (y) (sub y 1))) n)))"),
    ("result-of-an-unknown-call", "(lam (n) (let (app (lam (f x) (f x))) (let (mk (lam (k) (if (eq k 1000) (lam (y) (add y k)) (lam (y) (sub y k))))) (let (g (app mk n)) (g 3)))))"),
    ("loop-carried-closure", "(lam (n) ((rec f (k g) (if (le k 0) (g n) (f (sub k 1) g))) 3 (lam (x) (add x 1))))"),
    ("closure-passed-down-a-chain", "(lam (n) (let (a (lam (f) (f n))) (let (b (lam (g) (a g))) (b (lam (y) (add y 1))))))"),
];

/// `check` of `h` on a checker-sized stack: `None` when the reading declines the term or the tree is too large.
fn contained(s: TermStore, h: Hash, fuel: usize) -> Result<Option<Checked>, String> {
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(move || {
            let Ok(reach) = closures(&s, h) else { return Ok(None) };
            let k = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
            check(&s, h, &reach, &grid(k, &inputs(&s, h, &VALS, 6)), fuel)
        })
        .unwrap()
        .join()
        .unwrap_or_else(|_| Err("panicked".into()))
}

#[test]
fn every_closure_call_the_interpreter_makes_on_a_fixture_is_in_its_sites_class() {
    let mut terms: Vec<(String, TermStore, Hash)> = census().into_iter().map(|(n, s, h)| (n.to_string(), s, h)).collect();
    for (name, src) in FLOWS.iter().copied().chain(SHAPES.iter().map(|&(n, s, _)| (n, s))) {
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, src).unwrap_or_else(|e| panic!("{name}: {e}"));
        terms.push((name.to_string(), s, h));
    }
    let (mut read, mut calls, mut bad) = (0, 0, vec![]);
    for (name, s, h) in terms {
        match contained(s, h, 50_000).unwrap_or_else(|e| panic!("{name}: {e}")) {
            None => {}
            Some(c) => {
                read += 1;
                calls += c.calls;
                bad.extend(c.violations.iter().map(|v| format!("{name}: {v:?}")));
                bad.extend(c.width_violations.iter().map(|v| format!("{name}: {v}")));
            }
        }
    }
    assert!(bad.is_empty(), "a closure call entered a lambda its site's class lacks, or a width the form does not give:\n{}", bad.join("\n"));
    assert!(read > 0 && calls > 0, "{read} terms read, {calls} closure calls observed: the check saw nothing");
    println!("closure_containment fixtures: {read} terms read, {calls} closure calls, 0 violations");
}

/// The compile fuzz's generators (`testing/fuzz_gen.rs`) on a fixed list of seeds: `gen_program` (plain, tail and
/// non-tail recursive, and closure-typed recursive terms) and the redex-rich terms, which hold closure arguments,
/// partial applications and calls through a parameter.
#[test]
fn every_closure_call_the_interpreter_makes_on_a_generated_term_is_in_its_sites_class() {
    use crate::testing::fuzz_gen::{redex_rich_ops, Ops};
    generated_terms_stay_in_their_sites_class(&Ops::pinned(), &redex_rich_ops());
}

/// The same terms with `gen_program` drawing every operator that cannot trap (`Ops::every_safe`) and the redex-rich
/// terms every row of the operator table (`PrimOp::all`).
#[test]
fn every_closure_call_on_a_generated_term_drawing_every_operator_is_in_its_sites_class() {
    use crate::testing::fuzz_gen::Ops;
    generated_terms_stay_in_their_sites_class(&Ops::every_safe(), &crate::lang::term::PrimOp::all());
}

fn generated_terms_stay_in_their_sites_class(ops: &crate::testing::fuzz_gen::Ops, redex_ops: &[crate::lang::term::PrimOp]) {
    use crate::testing::fuzz_gen::{gen_program, gen_redex_rich_with};
    use tatic_rng::SplitMix64 as Rng;
    const SEEDS: u64 = 400;
    let (mut read, mut calls, mut bad) = (0, 0, vec![]);
    for seed in 0..SEEDS {
        for kind in 0..2 {
            let mut rng = Rng::new(0x00C0_17A1_0000_u64 ^ (kind << 32) ^ seed);
            let mut s = TermStore::new();
            let h = if kind == 0 {
                gen_program(&mut rng, &mut s, ops).0
            } else {
                let e = gen_redex_rich_with(&mut rng, &mut s, 2, 4, redex_ops);
                let inner = s.abs(e);
                s.abs(inner)
            };
            let name = format!("kind {kind} seed {seed}");
            if let Some(c) = contained(s, h, 50_000).unwrap_or_else(|e| panic!("{name}: {e}")) {
                read += 1;
                calls += c.calls;
                bad.extend(c.violations.iter().map(|v| format!("{name}: {v:?}")));
                bad.extend(c.width_violations.iter().map(|v| format!("{name}: {v}")));
            }
        }
    }
    assert!(bad.is_empty(), "a closure call entered a lambda its site's class lacks, or a width the form does not give:\n{}", bad.join("\n"));
    assert!(read > 0 && calls > 0, "{read} terms read, {calls} closure calls observed: the check saw nothing");
    println!("closure_containment generated: {read} of {} terms read, {calls} closure calls, 0 violations", 2 * SEEDS);
}

/// Each census term (the hash first, the printed term last, tab-separated: `TATIC_TRACE_IN`) on `VALS`, to a step bound
/// (`TATIC_TRACE_FUEL`, default 20000): terms run, closure calls observed, violations. A violation is a soundness
/// finding about the reading, so the test fails on one after printing every term, site and callee.
#[test]
#[ignore = "reads TATIC_TRACE_IN; a replay of a census, not a check"]
fn census_containment() {
    let input = std::env::var("TATIC_TRACE_IN").expect("TATIC_TRACE_IN is not set");
    let fuel = std::env::var("TATIC_TRACE_FUEL").map_or(20_000, |f| f.parse().expect("TATIC_TRACE_FUEL is a number"));
    let (mut rows, mut declined, mut huge, mut runs, mut finished, mut calls) = (0, 0, 0, 0, 0, 0);
    let (mut violations, mut mismatches, mut widths) = (0, 0, 0);
    for line in std::fs::read_to_string(&input).unwrap().lines().filter(|l| !l.is_empty()) {
        let (hash, term) = (line.split('\t').next().unwrap(), line.rsplit('\t').next().unwrap());
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, term).unwrap_or_else(|e| panic!("`{term}` does not parse: {e:?}"));
        assert_eq!(h.to_hex().as_str(), hash, "the term `{term}` is not the row's");
        rows += 1;
        match contained(s, h, fuel) {
            Ok(None) => {
                // the reading declined it, or the tree is too large: told apart by asking the reading again
                let mut s = TermStore::new();
                let h = crate::lang::syntax::parse(&mut s, term).unwrap();
                if std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(move || closures(&s, h).is_err()).unwrap().join().unwrap() {
                    declined += 1;
                } else {
                    huge += 1;
                }
            }
            Ok(Some(c)) => {
                runs += c.runs;
                finished += c.finished;
                calls += c.calls;
                for w in &c.width_violations {
                    widths += 1;
                    println!("WIDTH {hash}: {w}\n  {term}");
                }
                for v in &c.violations {
                    violations += 1;
                    println!("VIOLATION {hash} args {:?}: owner {} site {} entered {}, class {:?}\n  {term}", v.args, v.call.owner, v.call.ordinal, v.call.callee, v.class);
                }
            }
            Err(e) => {
                mismatches += 1;
                println!("MISMATCH {hash}: {e}\n  {term}");
            }
        }
    }
    println!(
        "census_containment: {rows} terms, {declined} declined by the reading, {huge} too large for the tree, {runs} runs ({finished} finished within {fuel} steps), {calls} closure calls observed, {violations} violations, {widths} width violations, {mismatches} mapping or result mismatches"
    );
    assert_eq!(violations, 0, "the reading's class lacks a lambda the interpreter entered");
    assert_eq!(widths, 0, "a site's form gives a width its callee does not take");
    assert_eq!(mismatches, 0, "the tree and the reading, or the tree and lang::eval, disagree");
}
