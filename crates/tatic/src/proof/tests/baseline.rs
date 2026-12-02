//! The v0.8 baseline fixture: one row per census term (doc 15, "v0.7's first steps: the census and the
//! emit spike"), measured at `eba0891` behaviour. Later tasks compare the branch against it.
use super::*;
use crate::jit::{shape, JitEngine};
use crate::lang::term::Hash;
use crate::support::samples::corpus;
use crate::testing::test_corpus as tc;

/// What one census term does through the real pipeline.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct BaseRow {
    pub(super) name: &'static str,
    pub(super) installs: bool,
    pub(super) compiled: u64,
    pub(super) specialised: u64,
    pub(super) tree: u64,
}

/// Rows whose `installs` may go from false to true and never back (Goal 5's one exception); for these,
/// when `installs` changed, `compiled` and `specialised` are not compared.
pub(super) const HELD_OUT: &[&str] = &["held_out_a", "held_out_b"];

/// Census 1-23 (`samples::corpus`) then 24-38 (`test_corpus`), in the census list's order.
pub(super) fn census() -> Vec<(&'static str, TermStore, Hash)> {
    let mut v = corpus();
    let builders: [(&'static str, fn(&mut TermStore) -> Hash); 17] = [
        ("open_redex_probe", tc::open_redex_probe),
        ("oversized_source_with_a_shrinking_step", tc::oversized_source_with_a_shrinking_step),
        ("doubling_d4", |s| tc::doubling(s, 4)),
        ("inconsistent_arity_parameter", tc::inconsistent_arity_parameter),
        ("inconsistent_arity_saturating_instance", tc::inconsistent_arity_saturating_instance),
        ("inconsistent_arity_under_applying_instance", tc::inconsistent_arity_under_applying_instance),
        ("inconsistent_arity_capturing_instance", tc::inconsistent_arity_capturing_instance),
        ("inconsistent_arity_runtime_chosen_instance", tc::inconsistent_arity_runtime_chosen_instance),
        ("inconsistent_arity_iterate", tc::inconsistent_arity_iterate),
        ("iterate_creating_a_closure_over_g", tc::iterate_creating_a_closure_over_g),
        ("let_bound_factorial_10", tc::let_bound_factorial_10),
        ("calls_a_capturing_closure_picked_by_if", tc::calls_a_capturing_closure_picked_by_if),
        ("a_pap_of_a_self_recursive_combinator", tc::a_pap_of_a_self_recursive_combinator),
        ("a_pap_of_a_capturing_self_recursive_combinator", tc::a_pap_of_a_capturing_self_recursive_combinator),
        ("over_application_if_between_closures_of_params", tc::over_application_if_between_closures_of_params),
        ("held_out_a", tc::held_out_a),
        ("held_out_b", tc::held_out_b),
    ];
    for (name, build) in builders {
        let mut s = TermStore::new();
        let h = build(&mut s);
        v.push((name, s, h));
    }
    v
}

fn measure(name: &'static str, s: &TermStore, h: Hash) -> BaseRow {
    let arity = shape::peel(s, h).map(|p| p.0).unwrap_or(0);
    let mut jit = JitEngine::new();
    let _ = jit.apply(s, h, &vec![5; arity]);
    let tree = match compile::compile_specialised(s, h) {
        Some(c) => match &c.specialised {
            Some((ss, t)) => compile::tree_size(ss, *t),
            None => compile::tree_size(s, h),
        },
        None => compile::tree_size(s, h),
    };
    BaseRow { name, installs: jit.stats.compiled == 1, compiled: jit.stats.compiled, specialised: jit.stats.specialised, tree }
}

const BASELINE: &[BaseRow] = &[
    BaseRow { name: "factorial", installs: true, compiled: 1, specialised: 0, tree: 14 },
    BaseRow { name: "redundant_arithmetic_recursion", installs: true, compiled: 1, specialised: 0, tree: 18 },
    BaseRow { name: "fib", installs: true, compiled: 1, specialised: 0, tree: 18 },
    BaseRow { name: "gcd", installs: true, compiled: 1, specialised: 0, tree: 15 },
    BaseRow { name: "gcd_with_two_base_cases", installs: true, compiled: 1, specialised: 0, tree: 20 },
    BaseRow { name: "capturing_closure_loop", installs: true, compiled: 1, specialised: 1, tree: 17 },
    BaseRow { name: "partial_application_loop", installs: true, compiled: 1, specialised: 1, tree: 17 },
    BaseRow { name: "closure_typed_loop_carried_parameter_loop", installs: true, compiled: 1, specialised: 0, tree: 29 },
    BaseRow { name: "inconsistent_arity_loop_carried_parameter_loop", installs: true, compiled: 1, specialised: 0, tree: 38 },
    BaseRow { name: "straight_line", installs: true, compiled: 1, specialised: 0, tree: 12 },
    BaseRow { name: "twice", installs: false, compiled: 0, specialised: 0, tree: 7 },
    BaseRow { name: "inc", installs: true, compiled: 1, specialised: 0, tree: 4 },
    BaseRow { name: "twice_inc_5", installs: true, compiled: 1, specialised: 1, tree: 8 },
    BaseRow { name: "a_capturing_closure_call", installs: true, compiled: 1, specialised: 1, tree: 4 },
    BaseRow { name: "a_pap_non_capturing", installs: true, compiled: 1, specialised: 1, tree: 3 },
    BaseRow { name: "a_pap_capturing", installs: true, compiled: 1, specialised: 1, tree: 6 },
    BaseRow { name: "iterate", installs: false, compiled: 0, specialised: 0, tree: 20 },
    BaseRow { name: "non_tail_closure_carrying_recursion", installs: true, compiled: 1, specialised: 0, tree: 31 },
    BaseRow { name: "branching_non_tail_closure_carrying_recursion", installs: true, compiled: 1, specialised: 0, tree: 32 },
    BaseRow { name: "over_application_if_between_closures", installs: true, compiled: 1, specialised: 0, tree: 24 },
    BaseRow { name: "over_application_pap_producing_root", installs: true, compiled: 1, specialised: 1, tree: 5 },
    BaseRow { name: "tail_recursive_loop_with_if_between_closures_self_call_arg", installs: true, compiled: 1, specialised: 0, tree: 27 },
    BaseRow { name: "tail_recursive_loop_with_pap_producing_root_self_call_arg", installs: true, compiled: 1, specialised: 1, tree: 18 },
    BaseRow { name: "open_redex_probe", installs: false, compiled: 0, specialised: 0, tree: 10 },
    BaseRow { name: "oversized_source_with_a_shrinking_step", installs: true, compiled: 1, specialised: 0, tree: 8196 },
    BaseRow { name: "doubling_d4", installs: true, compiled: 1, specialised: 0, tree: 32 },
    BaseRow { name: "inconsistent_arity_parameter", installs: false, compiled: 0, specialised: 0, tree: 10 },
    BaseRow { name: "inconsistent_arity_saturating_instance", installs: true, compiled: 1, specialised: 1, tree: 11 },
    BaseRow { name: "inconsistent_arity_under_applying_instance", installs: true, compiled: 1, specialised: 0, tree: 18 },
    BaseRow { name: "inconsistent_arity_capturing_instance", installs: true, compiled: 1, specialised: 1, tree: 25 },
    BaseRow { name: "inconsistent_arity_runtime_chosen_instance", installs: true, compiled: 1, specialised: 1, tree: 35 },
    BaseRow { name: "inconsistent_arity_iterate", installs: false, compiled: 0, specialised: 0, tree: 29 },
    BaseRow { name: "iterate_creating_a_closure_over_g", installs: false, compiled: 0, specialised: 0, tree: 26 },
    BaseRow { name: "let_bound_factorial_10", installs: true, compiled: 1, specialised: 1, tree: 16 },
    BaseRow { name: "calls_a_capturing_closure_picked_by_if", installs: true, compiled: 1, specialised: 1, tree: 18 },
    BaseRow { name: "a_pap_of_a_self_recursive_combinator", installs: true, compiled: 1, specialised: 1, tree: 33 },
    BaseRow { name: "a_pap_of_a_capturing_self_recursive_combinator", installs: true, compiled: 1, specialised: 1, tree: 36 },
    BaseRow { name: "over_application_if_between_closures_of_params", installs: true, compiled: 1, specialised: 0, tree: 27 },
    BaseRow { name: "held_out_a", installs: true, compiled: 1, specialised: 0, tree: 28 },
    BaseRow { name: "held_out_b", installs: true, compiled: 1, specialised: 0, tree: 19 },
];

#[test]
fn baseline_fixture_matches() {
    let terms = census();
    for (name, _, _) in &terms {
        assert_eq!(BASELINE.iter().filter(|r| r.name == *name).count(), 1, "no row for {name}, or more than one");
    }
    for r in BASELINE {
        assert!(terms.iter().any(|(n, _, _)| *n == r.name), "row {} names no census term", r.name);
    }
    for (name, s, h) in &terms {
        let want = BASELINE.iter().find(|r| r.name == *name).unwrap();
        let got = measure(name, s, *h);
        if HELD_OUT.contains(name) && got.installs != want.installs {
            assert!(got.installs && !want.installs, "{name}: a held-out row's installs may go false to true, never back");
            assert_eq!((got.tree, got.name), (want.tree, want.name), "{name}");
        } else {
            // after S2b the tree is not compared: only what the pipeline does with the term
            assert_eq!((got.installs, got.compiled, got.specialised), (want.installs, want.compiled, want.specialised), "{name}");
        }
    }
}

#[test]
#[ignore]
fn print_baseline_rows() {
    for (name, s, h) in census() {
        let r = measure(name, &s, h);
        println!(
            "    BaseRow {{ name: {:?}, installs: {}, compiled: {}, specialised: {}, tree: {} }},",
            r.name, r.installs, r.compiled, r.specialised, r.tree
        );
    }
}

/// Whether `code` holds a `Raw` line at any depth.
fn has_raw(code: &[tatic_wasm::machine::Ins]) -> bool {
    use tatic_wasm::machine::Ins;
    code.iter().any(|i| match i {
        Ins::Raw(_) => true,
        Ins::If(t, e) => has_raw(t) || has_raw(e),
        _ => false,
    })
}

/// What the gate's statement would need of one term's specialised fragment (spec S2c and S3 targets).
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Member {
    name: &'static str,
    /// No `Raw` at any depth in any record of the specialised fragment.
    no_raw: bool,
    /// `records()` holds only the entry.
    single_entry: bool,
    /// The stage whose statement is to cover it.
    stage: &'static str,
}

fn measure_member(name: &'static str, stage: &'static str, s: &TermStore, h: Hash) -> Member {
    let c = compile::compile_specialised(s, h).expect("a membership target compiles");
    let records = c.frag.records();
    Member {
        name,
        no_raw: records.iter().flatten().all(|e| !has_raw(&e.code)),
        single_entry: records.iter().flatten().count() == 1,
        stage,
    }
}

/// Goal 1 targets (stage S2c) then Goal 2 targets (stage S3).
const TARGETS: &[(&str, &str)] = &[
    ("capturing_closure_loop", "S2c"),
    ("partial_application_loop", "S2c"),
    ("factorial", "S2c"),
    ("redundant_arithmetic_recursion", "S2c"),
    ("fib", "S2c"),
    ("twice_inc_5", "S3"),
    ("let_bound_factorial_10", "S3"),
    ("tail_recursive_loop_with_pap_producing_root_self_call_arg", "S3"),
];

fn measure_members() -> Vec<Member> {
    let terms = census();
    TARGETS
        .iter()
        .map(|(name, stage)| {
            let (n, s, h) = terms.iter().find(|(n, ..)| n == name).unwrap_or_else(|| panic!("no census term {name}"));
            measure_member(n, stage, s, *h)
        })
        .collect()
}

const MEMBERSHIP: &[Member] = &[
    Member { name: "capturing_closure_loop", no_raw: true, single_entry: true, stage: "S2c" },
    Member { name: "partial_application_loop", no_raw: true, single_entry: true, stage: "S2c" },
    Member { name: "factorial", no_raw: true, single_entry: true, stage: "S2c" },
    Member { name: "redundant_arithmetic_recursion", no_raw: true, single_entry: true, stage: "S2c" },
    Member { name: "fib", no_raw: true, single_entry: true, stage: "S2c" },
    Member { name: "twice_inc_5", no_raw: true, single_entry: false, stage: "S3" },
    Member { name: "let_bound_factorial_10", no_raw: true, single_entry: false, stage: "S3" },
    Member { name: "tail_recursive_loop_with_pap_producing_root_self_call_arg", no_raw: true, single_entry: false, stage: "S3" },
];

#[test]
fn membership_matches() {
    assert_eq!(measure_members(), MEMBERSHIP);
}

#[test]
#[ignore]
fn print_membership_rows() {
    for m in measure_members() {
        println!(
            "    Member {{ name: {:?}, no_raw: {}, single_entry: {}, stage: {:?} }},",
            m.name, m.no_raw, m.single_entry, m.stage
        );
    }
}

/// Every `Func` of every census term's fragment declares exactly `locals() - width` `(local i64)` lines (its scratch
/// slots, which the printer derives from the code), and `wat()` holds that text.
#[test]
fn every_function_header_declares_exactly_its_scratch_locals() {
    let mut funcs = 0;
    for (name, s, h) in census() {
        for frag in compile::compile_specialised(&s, h).map(|c| c.frag).into_iter().chain(compile::try_compile(&s, h)) {
            let wat = frag.wat();
            for (pos, rec) in frag.records().iter().enumerate() {
                let Some(e) = rec else { continue };
                let mut text = String::new();
                tatic_wasm::print::print_func(tatic_wasm::wasm::table(), pos, frag.entry_pos, e, &mut text);
                assert!(wat.contains(&text), "{name}: wat() lacks the function at {pos}");
                assert_eq!(text.matches("(local ").count(), e.locals() - e.width, "{name}: the function at {pos}");
                assert_eq!(text.matches("(local i64)").count(), e.locals() - e.width, "{name}: the function at {pos}");
                funcs += 1;
            }
        }
    }
    assert!(funcs > 30, "only {funcs} functions seen");
}

/// What `gate` says of a term, as `try_install` would see it (the verdict's kind; the message is not compared).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Accepted,
    Rejected,
    NotCovered,
}

/// The verdict on the form `try_install` proves: the specialised term and fragment if there is one, else the term and
/// its own fragment; a term with no fragment never reaches `prove_install` and is `NotCovered`. Also whether the
/// fragment holds a `Raw` line.
fn measure_verdict(s: &TermStore, h: Hash) -> (Kind, bool) {
    use crate::proof::gate::{gate, Verdict};
    let Some(c) = compile::compile_specialised(s, h) else { return (Kind::NotCovered, false) };
    let raw = c.frag.records().iter().flatten().any(|e| has_raw(&e.code));
    let v = match &c.specialised {
        Some((s2, h2)) => gate(tatic_wasm::wasm::table(), s2, *h2, &c.frag),
        None => gate(tatic_wasm::wasm::table(), s, h, &c.frag),
    };
    let k = match v {
        Verdict::Accepted => Kind::Accepted,
        Verdict::Rejected(..) => Kind::Rejected,
        Verdict::NotCovered(_) => Kind::NotCovered,
    };
    (k, raw)
}

fn measure_verdicts() -> Vec<(&'static str, Kind, bool)> {
    census()
        .into_iter()
        .map(|(name, s, h)| {
            let (k, raw) = std::thread::Builder::new()
                .stack_size(tatic_kernel::CHECK_STACK)
                .spawn(move || measure_verdict(&s, h))
                .unwrap()
                .join()
                .unwrap();
            (name, k, raw)
        })
        .collect()
}

#[test]
#[ignore]
fn print_verdict_rows() {
    for (name, k, _) in measure_verdicts() {
        println!("    ({name:?}, Kind::{k:?}),");
    }
}

/// The gate's verdict kind of every census and held-out row, from `print_verdict_rows`. Goal 1 targets and the held-out rows are
/// `Accepted`; none is `Rejected` (each runs correct code: a `Rejected` row is a walk gap that loses an install).
pub(super) const VERDICTS: &[(&'static str, Kind)] = &[
    ("factorial", Kind::Accepted),
    ("redundant_arithmetic_recursion", Kind::Accepted),
    ("fib", Kind::Accepted),
    ("gcd", Kind::Accepted),
    ("gcd_with_two_base_cases", Kind::Accepted),
    ("capturing_closure_loop", Kind::Accepted),
    ("partial_application_loop", Kind::Accepted),
    ("closure_typed_loop_carried_parameter_loop", Kind::Accepted),
    ("inconsistent_arity_loop_carried_parameter_loop", Kind::Accepted),
    ("straight_line", Kind::Accepted),
    ("twice", Kind::Accepted),
    ("inc", Kind::Accepted),
    ("twice_inc_5", Kind::Accepted),
    ("a_capturing_closure_call", Kind::Accepted),
    ("a_pap_non_capturing", Kind::Accepted),
    ("a_pap_capturing", Kind::Accepted),
    ("iterate", Kind::Accepted),
    ("non_tail_closure_carrying_recursion", Kind::Accepted),
    ("branching_non_tail_closure_carrying_recursion", Kind::Accepted),
    ("over_application_if_between_closures", Kind::Accepted),
    ("over_application_pap_producing_root", Kind::Accepted),
    ("tail_recursive_loop_with_if_between_closures_self_call_arg", Kind::Accepted),
    ("tail_recursive_loop_with_pap_producing_root_self_call_arg", Kind::Accepted),
    ("open_redex_probe", Kind::NotCovered),
    ("oversized_source_with_a_shrinking_step", Kind::Accepted),
    ("doubling_d4", Kind::Accepted),
    ("inconsistent_arity_parameter", Kind::Accepted),
    ("inconsistent_arity_saturating_instance", Kind::Accepted),
    ("inconsistent_arity_under_applying_instance", Kind::Accepted),
    ("inconsistent_arity_capturing_instance", Kind::Accepted),
    ("inconsistent_arity_runtime_chosen_instance", Kind::Accepted),
    ("inconsistent_arity_iterate", Kind::Accepted),
    ("iterate_creating_a_closure_over_g", Kind::Accepted),
    ("let_bound_factorial_10", Kind::Accepted),
    ("calls_a_capturing_closure_picked_by_if", Kind::Accepted),
    ("a_pap_of_a_self_recursive_combinator", Kind::Accepted),
    ("a_pap_of_a_capturing_self_recursive_combinator", Kind::Accepted),
    ("over_application_if_between_closures_of_params", Kind::Accepted),
    ("held_out_a", Kind::Accepted),
    ("held_out_b", Kind::Accepted),
];

#[test]
fn verdicts_match() {
    let measured = measure_verdicts();
    assert_eq!(measured.len(), VERDICTS.len());
    for (name, kind, raw) in &measured {
        let want = VERDICTS.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("no verdict row for {name}")).1;
        assert_eq!(*kind, want, "{name}");
        assert_ne!(*kind, Kind::Rejected, "{name}: a census row must not be Rejected");
        if *raw {
            assert_eq!(*kind, Kind::NotCovered, "{name}: a Raw line is NotCovered (Goal 5)");
        }
    }
    for (name, _) in TARGETS.iter().filter(|(_, stage)| *stage == "S2c") {
        assert_eq!(VERDICTS.iter().find(|(n, _)| n == name).unwrap().1, Kind::Accepted, "Goal 1 target {name}");
    }
    for name in HELD_OUT {
        assert_eq!(VERDICTS.iter().find(|(n, _)| n == name).unwrap().1, Kind::Accepted, "held-out row {name}");
    }
}

/// Build and check work per `Accepted` census row (`census_work <name> <ok> <build> <check>`), the census rows'
/// counterpart of `gate.rs`'s `gate_work_by_shape`: a change to the generator or kernel is read against these counts.
/// Every such row compiles, its proof checks without the work cap, and the proof's inferred type is the statement
/// itself (`==`); otherwise the test fails. The lines are checked against the golden `gate_work_census.txt`
/// (`gate.rs#check_work_golden`).
#[test]
fn census_gate_work() {
    let mut out = String::new();
    for (name, s, h) in census() {
        if VERDICTS.iter().find(|(n, _)| *n == name).map(|r| r.1) != Some(Kind::Accepted) {
            continue;
        }
        let row = std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn(move || {
                let c = compile::compile_specialised(&s, h)?;
                let (s, h) = match &c.specialised {
                    Some((s2, h2)) => (s2, *h2),
                    None => (&s, h),
                };
                let work = super::gate::gate_work(s, h, &c.frag);
                // the proof's inferred type is the statement as built, not only `def_eq` to it (decision t2)
                let (p, st) = super::gate::built(s, h, &c.frag);
                let stated = tatic_kernel::infer(&tatic_kernel::Ctx::new(), &p).is_ok_and(|t| t == st);
                Some((work, stated))
            })
            .unwrap()
            .join()
            .unwrap();
        let ((ok, b, k), stated) = row.unwrap_or_else(|| panic!("{name}: an Accepted row does not compile"));
        let line = format!("census_work {name} {ok} {b} {k}");
        println!("{line}");
        out += &line;
        out += "\n";
        assert!(ok, "{name}: an Accepted row's proof does not check");
        assert!(stated, "{name}: the proof's inferred type is not the statement as built");
        // headroom under the work cap, whatever the cause (the trigger of PARKED's "A join continuation at a non-tail
        // `If`"): a row past a quarter of it fails here before it would be `NotCovered`
        let cap = crate::proof::gate::MAX_GATE_WORK;
        assert!(b + k <= cap / 4, "{name}: build {b} + check {k} is past a quarter of the work cap {cap}");
    }
    super::gate::check_work_golden("gate_work_census", &out);
}

/// The positions of `src`'s compiled module whose record has no source reading (`source_fn` is `None`), as the gate's
/// `build` reads them (`fast`, the module's own `nested`).
fn unread_positions(src: &str) -> Vec<usize> {
    let (s, _, frag) = super::gate::uncompiled(src);
    let (sources, records) = (frag.sources(), frag.records());
    let pos_of = |x: Hash| sources.iter().position(|t| *t == Some(x));
    let nest = crate::proof::gate::nested(&frag);
    (0..records.len())
        .filter(|&p| match (records[p], sources[p]) {
            (Some(r), Some(t)) => crate::proof::gate::source_fn(tatic_wasm::wasm::table(), &s, t, r, &records, &pos_of, true, nest).is_none(),
            _ => false,
        })
        .collect()
}

/// A capturing closure picked by an `if` that is not in tail position is read like any other position: no position of
/// the row's module is outside the source reading.
#[test]
fn the_capturing_if_row_is_read() {
    let unread = unread_positions("(lam (x) (let (g (if (lt 0 x) (lam (y) (add x y)) (lam (y) (sub x y)))) (g 5)))");
    assert!(unread.is_empty(), "{unread:?}");
}

/// The curry's construction, beyond the terms that reach it in the pipeline: every census term (which holds every
/// `samples::corpus()` term) curries to `None` or to a trace the checker accepts, whether or not the term compiles.
#[test]
fn every_census_term_curries_to_none_or_a_checked_trace() {
    let mut curried = Vec::new();
    for (name, s, h) in census() {
        if let Some(c) = crate::jit::specialise::curry(&s, h) {
            assert_eq!(crate::verify::spec_check::check(&c.store, c.term, &c.trace, h), Ok(()), "{name}");
            curried.push(name);
        }
    }
    for row in [
        "inconsistent_arity_capturing_instance",
        "inconsistent_arity_runtime_chosen_instance",
        "a_pap_of_a_self_recursive_combinator",
        "a_pap_of_a_capturing_self_recursive_combinator",
    ] {
        assert!(curried.contains(&row), "{row} is not curried: {curried:?}");
    }
}

/// Whether `a` and `b` hold the same steps in any order.
fn is_permutation(a: &[crate::verify::spec_check::Step], b: &[crate::verify::spec_check::Step]) -> bool {
    let mut rest = b.to_vec();
    a.len() == b.len() && a.iter().all(|x| rest.iter().position(|y| y == x).map(|i| rest.swap_remove(i)).is_some())
}

/// Every curry trace of the census and of the expansion shapes: a trace with a step dropped, or an `Eta` retargeted at
/// another redex of the trace or at the result, is rejected by `check` unless it is a permutation of the trace; two
/// adjacent steps swapped are tolerated only when `check` accepts them (a valid reordering).
#[test]
fn every_mutated_curry_trace_is_rejected_unless_it_reorders_the_same_steps() {
    use crate::verify::spec_check::{check, Step};
    let expansions = tc::rec_expansions().into_iter().map(|(name, src, _)| {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, &src);
        (name, s, h)
    });
    let (mut mutants, mut reorderings) = (0, 0);
    for (name, s, base) in census().into_iter().chain(expansions) {
        let Some(c) = crate::jit::specialise::curry(&s, base) else { continue };
        let t = &c.trace;
        let mut must_reject = Vec::new();
        for i in 0..t.len() {
            let mut m = t.clone();
            m.remove(i);
            must_reject.push((m, format!("dropping step {i}")));
        }
        for i in 0..t.len().saturating_sub(1) {
            let mut m = t.clone();
            m.swap(i, i + 1);
            mutants += 1;
            if m != *t && check(&c.store, c.term, &m, base).is_ok() {
                reorderings += 1;
            }
        }
        let targets: Vec<_> = t.iter().map(|&(Step::BetaV { redex } | Step::Eta { redex })| redex).chain([c.term]).collect();
        for (i, step) in t.iter().enumerate() {
            let Step::Eta { redex } = *step else { continue };
            for &other in targets.iter().filter(|&&u| u != redex) {
                let mut m = t.clone();
                m[i] = Step::Eta { redex: other };
                must_reject.push((m, format!("retargeting step {i}")));
            }
        }
        for (m, what) in must_reject {
            mutants += 1;
            if check(&c.store, c.term, &m, base).is_ok() {
                assert!(is_permutation(&m, t), "{name}: {what} was accepted: {m:?}");
                reorderings += 1;
            }
        }
    }
    eprintln!("curry trace mutants: {mutants}, accepted reorderings: {reorderings}");
    assert!(mutants > 0);
}
