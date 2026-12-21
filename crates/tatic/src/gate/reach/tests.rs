//! The reading's scan (`reach/scan.rs`: `UseCounts`, `scan`, `resolve`) and its kind check (`reach.rs#kinds_agree`):
//! each test pins one rule. For the scan a term is read as the parameter counts of its positions, which only say what the
//! scan found: the terms are not all well typed (the scan is syntactic, so they are read without the kind check), and a
//! count of one beside a call of two arguments is the reading refusing nothing, only reading it one argument at a time.

use super::scan::Ctx;
use super::*;
use crate::lang::syntax::parse;

/// The positions' parameter counts of two or more (the entry and the heads of one parameter read as one), sorted; `None`
/// when the module is not read at all (`closures_unkinded` is `None`: a flat call would meet a closure of another width).
fn wide(src: &str) -> Option<Vec<usize>> {
    let mut s = TermStore::new();
    let h = parse(&mut s, src).unwrap();
    let mut w: Vec<usize> = closures_unkinded(&s, h).ok()?.positions.counts.into_iter().filter(|&c| c >= 2).collect();
    w.sort_unstable();
    Some(w)
}

/// A cycle of passes-on (a `Rec` handing its parameters to itself swapped) keeps the meet of its atoms: `x` is called with
/// two arguments and `y` with three, and each is handed to the other, so neither closure is read as a chain of its own.
#[test]
fn a_cycle_of_passes_on_keeps_the_meet_of_its_atoms() {
    let swapped = "(lam (n) ((rec f (i x y) (if (le i 0) (add (x i n) (y n i n)) (f (sub i 1) y x))) n (lam (a b) (add a b)) (lam (c d e) (sub c (add d e)))))";
    // the `Rec`'s own three parameters are the only wide position
    assert_eq!(wide(swapped), Some(vec![3]));
    let kept = swapped.replace("(f (sub i 1) y x)", "(f (sub i 1) x y)");
    assert_ne!(kept, swapped);
    // handed back at its own position nothing is lost: the closures keep their chains
    assert_eq!(wide(&kept), Some(vec![2, 3, 3]));
}

/// A saturated call's value takes its context's count: the identity head's result is what `f` calls.
#[test]
fn a_saturated_calls_value_takes_its_contexts_count() {
    let id_into = |call: &str| format!("(lam (n) ((lam (f) (add {call} 1)) ((lam (x) x) (lam (a b) (add a b)))))");
    assert_eq!(wide(&id_into("(f n 1)")), Some(vec![2]));
    // called with one argument, the closure it returns is one of one parameter: nothing says it takes two
    assert_eq!(wide(&id_into("(f n)")), Some(vec![]));
}

/// An over-applied head's result meets `n - m`: the closure its body returns is called with what is left over.
#[test]
fn an_over_applied_heads_result_takes_the_arguments_left_over() {
    let head = "(lam (k) (if (le k 0) (lam (a b c) (add a (add b c))) (lam (a b c) (sub a (sub b c)))))";
    assert_eq!(wide(&format!("(lam (n) ({head} n 1 2 3))")), Some(vec![3, 3]));
    // two left over, handed to a parameter that calls it with one more: the leaves take two of their three
    assert_eq!(wide(&format!("(lam (n) ((lam (g) (g 7)) ({head} n 1 2)))")), Some(vec![2, 2]));
}

/// A lambda used as a value has callers the scan does not see, so its parameters meet one: the lambda that is a head
/// of one call and the argument of another reads the closure it is given as one parameter, which is what the other
/// caller may pass.
#[test]
fn a_lambda_used_as_a_value_has_its_parameters_read_as_one() {
    let head = "(lam (f) (add (f n 1) 0))";
    let call = format!("(lam (n) ({head} (lam (a b) (add a b))))");
    assert_eq!(wide(&call), Some(vec![2]));
    let both = format!("(lam (n) (add ({head} (lam (a b) (add a b))) ((lam (k) (k (lam (c d) (sub c d)))) {head})))");
    assert_eq!(wide(&both), Some(vec![]));
}

/// A term the scan must not group: a parameter called with two arguments and with one reads one (calls of different
/// lengths meet one), where the same term called alike is grouped.
#[test]
fn calls_of_two_different_lengths_read_one() {
    let two = |second: &str| format!("(lam (n) ((lam (f) (add (f n 1) {second})) (lam (a b) (add a b))))");
    assert_eq!(wide(&two("(f n 2)")), Some(vec![2]));
    assert_eq!(wide(&two("(f n)")), Some(vec![]));
}

/// The arguments of a self call are the owner's own parameters: a literal lambda written there is read as the
/// parameter's uses say, as the entry's is.
#[test]
fn a_literal_lambda_in_a_self_calls_argument_takes_the_parameters_count() {
    let term = "(lam (x) ((rec f (i p) (if (le i 0) (p i 1) (f (sub i 1) (lam (a b) (add a b))))) x (lam (a b) (sub a b))))";
    assert_eq!(wide(term), Some(vec![2, 2, 2]));
}

/// The pass-until-stable solver `UseCounts::solve` replaced: lower every node to the meet of its dependencies
/// until none moves, with no budget. It is the specification the worklist is checked against.
fn solve_passes(u: &mut UseCounts) {
    u.val.clone_from(&u.atom);
    loop {
        let mut moved = false;
        for n in 0..u.val.len() {
            let v = u.deps[n].iter().fold(u.val[n], |v, &d| UseCounts::meet(v, u.val[d]));
            moved |= v != u.val[n];
            u.val[n] = v;
        }
        if !moved {
            return;
        }
    }
}

/// The most steps `solve` may charge on a graph: building the reverse edges, then each node popped at most twice with
/// its edges.
fn bound(u: &UseCounts) -> usize {
    3 * (u.val.len() + u.deps.iter().map(Vec::len).sum::<usize>())
}

/// Random graphs with cycles, self edges and every atom: the worklist's values are the passes', and its steps stay
/// inside `3 * (nodes + edges)`.
#[test]
fn the_worklist_solves_every_random_graph_as_the_passes_do() {
    let mut s = TermStore::new();
    let h = parse(&mut s, "(lam (a) a)").unwrap();
    let mut rng = tatic_rng::SplitMix64::new(5);
    for round in 0..3000 {
        let mut u = UseCounts::default();
        let n = 1 + rng.below(14) as usize;
        let ids: Vec<usize> = (0..n).map(|k| u.node(h, k)).collect();
        for &i in &ids {
            match rng.below(5) {
                0 => u.flow(i, Ctx::Count(1)),
                1 => u.flow(i, Ctx::Count(2)),
                2 => u.flow(i, Ctx::Count(3)),
                _ => {}
            }
            for _ in 0..rng.below(4) {
                let d = ids[rng.below(n as u32) as usize];
                u.flow(i, Ctx::Node(d));
            }
        }
        let mut want = u.clone();
        solve_passes(&mut want);
        let mut steps = 0;
        assert_eq!(u.solve(&mut steps), Ok(()), "round {round}");
        assert_eq!(u.val, want.val, "round {round}");
        assert!(steps <= bound(&u), "round {round}: {steps} steps for {} nodes", u.val.len());
    }
}

/// `solve` charges the reverse edges (nodes + edges), each node popped and the edges out of it, against `WALK_STEPS`, and
/// gives up past it. A chain of three nodes that hand a count down: 3 + 2, then two pops of 2 (the end of the chain has no
/// dependents, so it is not queued) = 9.
#[test]
fn solve_charges_each_edge_visit_and_stops_past_the_step_budget() {
    let mut s = TermStore::new();
    let h = parse(&mut s, "(lam (a) a)").unwrap();
    let chain = || {
        let mut u = UseCounts::default();
        let n: Vec<usize> = (0..3).map(|k| u.node(h, k)).collect();
        u.flow(n[0], Ctx::Node(n[1]));
        u.flow(n[1], Ctx::Node(n[2]));
        u.flow(n[2], Ctx::Count(2));
        u
    };
    let mut steps = 0;
    let mut u = chain();
    assert_eq!(u.solve(&mut steps), Ok(()));
    assert_eq!(u.val, vec![2, 2, 2]);
    assert_eq!(steps, 9);
    let mut steps = WALK_STEPS - 9;
    assert_eq!(chain().solve(&mut steps), Ok(()));
    let mut steps = WALK_STEPS - 8;
    assert_eq!(chain().solve(&mut steps), Err(crate::jit::shape::Why::Steps));
}

/// The solver's worst case: every node lowered twice, each with its edges looked at twice. A chain of `d` nodes that hand
/// a count down, with a source of 3 at its bottom and a source of 2 one hop behind it: the 3 runs up the chain, and the 2
/// (which meets it as 1) follows one node behind, lowering each node again.
fn two_waves(d: usize) -> UseCounts {
    let mut s = TermStore::new();
    let h = parse(&mut s, "(lam (a) a)").unwrap();
    let mut u = UseCounts::default();
    let c: Vec<usize> = (0..d).map(|k| u.node(h, k)).collect();
    for k in 0..d - 1 {
        u.flow(c[k], Ctx::Node(c[k + 1]));
    }
    let (three, two, delay) = (u.node(h, d), u.node(h, d + 1), u.node(h, d + 2));
    u.flow(three, Ctx::Count(3));
    u.flow(two, Ctx::Count(2));
    u.flow(c[d - 1], Ctx::Node(three));
    u.flow(c[d - 1], Ctx::Node(delay));
    u.flow(delay, Ctx::Node(two));
    u
}

/// Linear on the family the passes took `d^2` on, and `3 * (nodes + edges)` on the one that hits the bound.
#[test]
fn the_worklist_is_linear_and_meets_its_bound_on_the_two_waves() {
    let steps = |u: &mut UseCounts| {
        let mut steps = 0;
        let mut p = u.clone();
        assert_eq!(u.solve(&mut steps), Ok(()));
        solve_passes(&mut p);
        assert_eq!(u.val, p.val);
        steps
    };
    for d in [10, 100, 1000, 10000] {
        let mut u = two_waves(d);
        let (n, e) = (u.val.len(), u.deps.iter().map(Vec::len).sum::<usize>());
        let st = steps(&mut u);
        // every chain node is 1 in the end (the 3 and the 2 meet), and every one was popped twice
        assert!(u.val[..d].iter().all(|&v| v == 1));
        assert!(st <= bound(&u), "d={d}: {st} steps");
        assert!(st >= 3 * (n + e) - 12, "d={d}: {st} steps is not near the bound {}", bound(&u));
    }
}

/// `d` lets that hand their parameter to the next, the innermost calling it with two arguments; the passes took
/// `4.1 d^2` steps on it and read it only up to 253 levels.
fn chain_term(d: usize) -> String {
    let mut body = format!("(add (p{d} x 1) 0)");
    for i in (0..d).rev() {
        body = format!("((lam (p{}) {body}) p{i})", i + 1);
    }
    format!("(lam (x) ((lam (p0) {body}) (lam (a b) (add a b))))")
}

/// The chain is read at depths past the passes' limit, in steps linear in the depth, and the closure is read as two
/// parameters.
#[test]
fn a_chain_of_passes_on_is_read_far_past_the_old_limit() {
    for d in [64, 253, 254, 256, 1250] {
        let steps = std::thread::Builder::new()
            .stack_size(tatic_kernel::CHECK_STACK)
            .spawn(move || {
                let mut s = TermStore::new();
                let h = parse(&mut s, &chain_term(d)).unwrap();
                let read = closures_unkinded(&s, h);
                assert!(read.is_ok_and(|r| r.positions.counts.iter().filter(|&&c| c == 2).count() == 1), "d={d}");
                read_cost(&s, h).expect("read").1
            })
            .unwrap()
            .join()
            .unwrap();
        // the scan, the solver and the walk: linear (about 2 d scan steps, 8 d solver steps, 3 d of the walk)
        assert!(steps <= 14 * d + 64, "d={d}: {steps} steps up to the end of the walk");
    }
}

/// Whether the reading, kind check included, takes the module.
fn reads(src: &str) -> bool {
    let mut s = TermStore::new();
    let h = parse(&mut s, src).unwrap();
    closures(&s, h).is_ok()
}

/// A class that holds a closure is no operand, no condition and not the entry's result, wherever the closure
/// comes from (a partial application, a branch, a capture, a callee's argument), so the reading never accepts a closure
/// word where the evaluator wants an `Int`.
#[test]
fn a_closure_never_reaches_an_operand_a_condition_or_the_entrys_result() {
    for (what, src) in [
        ("an operand", "(lam (x) (let (f (lam (a) (add a 1))) (add f x)))"),
        ("an operand, a partial application", "(lam (x) (add ((lam (a b) (add a b)) x) 1))"),
        ("an operand, a branch of an `if` between arities called", "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (add (let (h (if (lt 0 x) f g)) (h x)) 1))))"),
        ("a condition", "(lam (x) (let (f (lam (a b) (add a b))) (if (f x) x 1)))"),
        ("the entry's result, a partial application", "(lam (x) ((lam (a b) (add a b)) x))"),
        ("the entry's result, through a capture called at another width", "(lam (x) (let (g (lam (a b) (add a b))) (let (h (lam (y) (g y))) (h x))))"),
        ("the entry's result, an `if` between arities called", "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (let (h (if (lt 0 x) f g)) (h x)))))"),
        ("a callee's operand, the closure passed in", "(lam (x) (let (g (lam (a) (add a 1))) (g (lam (b) b))))"),
        ("an operand, one argument too few to an over-applied head", "(lam (x) (let (f (lam (a) (add a 1))) (add (f x) ((lam (a) (if (lt 0 a) (lam (b c) (add b c)) (lam (b c) (sub b c)))) x 3))))"),
    ] {
        assert!(!reads(src), "{what}: {src}");
    }
}

/// The same shapes with the closure called where it was a closure, and the closures the reading groups, are read.
#[test]
fn a_closure_that_is_called_where_it_is_a_closure_is_read() {
    for (what, src) in [
        ("a partial application, then called", "(lam (x) (add (let (h ((lam (a b) (add a b)) x)) (h 2)) 1))"),
        ("an over-application of a one-argument closure", "(lam (x) (let (g (lam (a b) (add a b))) (let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (add (g x 1) (f x 2)))))"),
        ("a closure in a branch, both called", "(lam (x) (let (h (if (lt 0 x) (lam (a) (add a 1)) (lam (a) (sub a 1)))) (add (h x) 1)))"),
    ] {
        assert!(reads(src), "{what}: {src}");
    }
}

/// A class that holds a number and a closure is refused even where no operand needs the number: a call through
/// it that meets the number runs the closure's table on a number (a record pointer that is not one), which does not trap.
/// The number is born at a literal, an arithmetic result or an entry parameter (the entry is called on `Int`s).
#[test]
fn a_class_that_holds_a_number_and_a_closure_is_refused() {
    for (what, src) in [
        ("an `if` between a closure and a literal, called", "(lam (x) (let (f (lam (a) (add a 1))) (let (h (if (lt 0 x) f 7)) (h x))))"),
        ("an `id` used at a number and at a closure", "(lam (x) (let (id (lam (c) c)) (add (id x) ((id (lam (a) (add a 1))) 3))))"),
        ("a closure handed to the entry's own parameter by a self call", "(rec f (n g) (if (le n 0) (g 1) (f (sub n 1) (lam (a) (add a 1)))))"),
    ] {
        assert!(!reads(src), "{what}: {src}");
    }
    // the same shapes where the `if` and the `id` keep to one kind are read
    assert!(reads("(lam (x) (let (f (lam (a) (add a 1))) (let (h (if (lt 0 x) f (lam (b) (sub b 1)))) (h x))))"));
    assert!(reads("(lam (x) (let (id (lam (c) c)) (add (id x) ((lam (a) (add a 1)) 3))))"));
}

/// What the check does not refuse, by design (spec D1: a call whose head holds no closure answers `z` on both sides and
/// the code traps there): a number called, in code that runs or in a dead branch.
#[test]
fn a_number_called_is_still_read() {
    assert!(reads("(lam (x) (let (f (lam (a) (add a 1))) (f x 2)))"));
    assert!(reads("(lam (x) (x 1))"));
}

/// An `If` that is a let's argument is the value the let's parameter holds, so its arms take the count the parameter's
/// uses say: two lambdas of two binders, called with two arguments, are each one function of two parameters.
#[test]
fn an_ifs_arms_take_the_count_of_its_context() {
    let term = |call: &str| format!("(lam (x) (let (f (if (lt 0 x) (lam (a b) (add a b)) (lam (a b) (sub a b)))) {call}))");
    assert_eq!(wide(&term("(f x 1)")), Some(vec![2, 2]));
    // called one argument at a time through a let, nothing says two
    assert_eq!(wide(&term("(let (g (f x)) (g 1))")), Some(vec![]));
}

/// A `Rec` takes its whole chain: a `Rec` of two binders bound by a let and called with one argument would be a
/// function of one parameter that returns a lambda under its own self binder, so the call's hop meets a member of
/// another width and the per-hop check refuses the term.
#[test]
fn a_rec_value_called_short_of_its_chain_is_not_read() {
    let term = |call: &str| format!("(lam (x) (let (g (rec f (a b) (if (le a 0) b (f (sub a 1) b)))) {call}))");
    assert_eq!(wide(&term("(g x 1)")), Some(vec![2]));
    assert_eq!(wide(&term("(let (h (g x)) (h 1))")), None);
}

/// The entry has no caller in the term: a `Rec` entry of two binders is read with both, as the engine calls it.
#[test]
fn a_rec_entry_is_read_with_its_whole_chain() {
    let mut s = TermStore::new();
    let h = parse(&mut s, "(rec f (n m) (if (le n 0) m (f (sub n 1) m)))").unwrap();
    assert_eq!(closures(&s, h).expect("read").positions.counts.last(), Some(&2));
}

/// An `if` with a `Rec` leaf has the chain its leaves share: a `Rec` of two binders beside a lambda of two binders,
/// called with two arguments, is one class of functions of two parameters (until 2026-12-16 the lambda was read at
/// one and the hop check refused the class). A lambda of three binders beside it takes the two the call gives (each
/// lambda resolves the node's count for itself) and returns a closure where the `Rec` returns a number, so the kind
/// check refuses the term, not the hop check; with no call to say two it takes its whole chain and the hop check does.
#[test]
fn an_if_with_a_rec_leaf_takes_the_chain_its_leaves_share() {
    let term = |other: &str| {
        format!("(lam (x) (let (h (if (lt x 3) (rec r (a b) (if (lt 0 a) (r (sub a 1) (add b a)) b)) {other})) (h x 1)))")
    };
    assert_eq!(wide(&term("(lam (a b) (add a b))")), Some(vec![2, 2]));
    assert!(reads(&term("(lam (a b) (add a b))")));
    assert_eq!(wide(&term("(lam (a b c) (add a (add b c)))")), Some(vec![2, 2]));
    assert!(!reads(&term("(lam (a b c) (add a (add b c)))")));
}

/// Every value that reaches a node reads the node's one count: a lambda beside a variable in an `If`, with the `If`
/// as a result called with two arguments, takes two as the closure the variable holds does, under a `Let` or not
/// (until 2026-12-20 the lambda's count was asked of the result's shape, which read one beside a leaf that is no
/// lambda, and of a `Let`'s body, which read one always: the class held two counts and the hop check refused it).
#[test]
fn a_lambda_beside_a_variable_takes_the_nodes_count() {
    let rec = "(rec h (n m) (if (le n 0) m (h (sub n 1) m)))";
    let term = |head: &str, held: &str| format!("(lam (x) ((lam (g) ({head} x 1 x)) {held}))");
    for held in [rec, "(lam (n m) m)"] {
        for head in [
            "(lam (v) (if (le v 0) g (lam (a b) 0)))",
            "(rec f (v) (if (le v 0) g (lam (a b) 0)))",
            "(rec f (v) (if (le v 0) g (let (r (f (sub v 1))) (lam (a b) 0))))",
            "(rec f (v) (if (le v 0) (lam (c d) 1) (let (r (f (sub v 1))) (lam (a b) 0))))",
        ] {
            assert!(reads(&term(head, held)), "{head} with {held}");
        }
    }
    assert_eq!(wide(&term("(lam (v) (if (le v 0) g (lam (a b) 0)))", "(lam (n m) m)")), Some(vec![2, 2]));
}

/// A lambda of one binder tells the node it is handed to: a loop parameter called with two arguments that
/// holds a lambda of two binders in one iteration and a lambda of one binder that returns a lambda in another is read
/// at one parameter throughout, since the lambda of one binder can be read no other way (until 2026-12-17 the node
/// said two, the class held two counts and the hop check refused the term). With lambdas of two binders only, the
/// node keeps two, with the rule and without: the last line pins that such a lambda says nothing.
#[test]
fn a_lambda_of_one_binder_handed_to_a_node_lowers_it_to_one() {
    let term = |other: &str| {
        format!("(lam (x) ((rec r (i h) (if (le i 0) (h x 1) (r (sub i 1) (if (lt i 2) (lam (a b) (add a b)) {other})))) 3 (lam (a b) (add a b))))")
    };
    assert!(reads(&term("(lam (a) (if (lt 0 a) (lam (b) (add b a)) (lam (b) (sub b 1))))")));
    assert_eq!(wide(&term("(lam (a) (if (lt 0 a) (lam (b) (add b a)) (lam (b) (sub b 1))))")), Some(vec![2]));
    assert_eq!(wide(&term("(lam (a b) (sub a b))")), Some(vec![2, 2, 2, 2]));
}

/// A `Rec` of one binder tells the node too: it takes its whole chain, one parameter, so a lambda of two binders in the
/// same loop parameter is read at one (until 2026-12-17 only a lambda said so, and the hop check refused the term).
#[test]
fn a_rec_of_one_binder_handed_to_a_node_lowers_it_to_one() {
    let term = |other: &str| {
        format!("(lam (x) ((rec r (i h) (if (le i 0) (h x 1) (r (sub i 1) {other}))) 3 (lam (a b) (add a b))))")
    };
    assert!(reads(&term("(rec g (a) (if (le a 0) (lam (b) (add b a)) (g (sub a 1))))")));
    assert_eq!(wide(&term("(rec g (a b) (if (le a 0) b (g (sub a 1) b)))")), Some(vec![2, 2, 2]));
}

/// The rule's cost, through the shared use nodes: one head lambda written twice is one node (keyed by its hash), so a
/// lambda of one binder handed to one occurrence lowers the lambda of two binders handed to the other, whose call was
/// grouped before the rule (`PARKED.md`, "Use nodes keyed by the lambda's hash"). Both are still read.
#[test]
fn a_lambda_of_one_binder_lowers_an_equal_heads_other_occurrence() {
    let term = |second: &str| format!("(lam (x) (add ((lam (f) (f x 1)) (lam (a b) (add a b))) ((lam (f) (f x 1)) {second})))");
    assert_eq!(wide(&term("(lam (a b) (sub a b))")), Some(vec![2, 2]));
    let nested = "(lam (a) (if (lt 0 a) (lam (b) (add b a)) (lam (b) (sub b 1))))";
    assert_eq!(wide(&term(nested)), Some(vec![]));
    assert!(reads(&term(nested)));
}

/// A `Rec` value that nothing calls is read with its whole chain, whatever its binder count: handed to a head the scan
/// does not know, it is one function of all its parameters (until 2026-12-16 the walk declined one of two binders
/// here, for the scan's count of one).
#[test]
fn a_rec_value_handed_to_an_unknown_head_is_read_with_its_whole_chain() {
    let term = |rec: &str| format!("(lam (x) ((lam (k) (add (k {rec}) x)) (lam (r) 7)))");
    assert_eq!(wide(&term("(rec f (a) (if (le a 0) a (f (sub a 1))))")), Some(vec![]));
    assert_eq!(wide(&term("(rec f (a b) (if (le a 0) b (f (sub a 1) b)))")), Some(vec![2]));
}

/// The per-hop check is what refuses a call that meets two widths when the scan's counts disagree: `f` is called with
/// two arguments, so its lambda takes two, while the lambda that reaches the same call through the identity `k` (an
/// unknown head to the scan) takes one. No number meets a closure here, so only `sites_agree` says no. The same term
/// with both lambdas bound directly is read.
#[test]
fn a_call_that_meets_two_widths_through_an_unknown_head_is_refused_by_the_hop_check() {
    let term = |g: &str| {
        format!("(lam (p) (let (k (lam (x) x)) (let (f (lam (a b) (add a b))) (let (g {g}) (let (h (if (lt 0 p) f g)) (h 1 2))))))")
    };
    assert!(reads(&term("(lam (a b) (sub a b))")));
    assert!(!reads(&term("(k (lam (a b) (sub a b)))")));
}

/// A known lambda called short of its chain says one to its result: what is left of it is a closure the scan does not
/// follow, so the closures its body answers are read one argument at a time. Here the `let`'s lambda `(n a b)` is given
/// `n` alone, the loop inside answers lambdas of two binders, and they are called one argument at a time through `f`
/// (until 2026-12-17 the result node heard nothing, those lambdas kept their chain of two, and the hop check refused
/// the term; reduced from `m1gen-2-274`, `docs/runs/2026-12-17/p4-six-expansions.tsv`).
#[test]
fn a_known_lambda_called_short_of_its_chain_says_one_to_its_result() {
    let term = "(lam (x) (let (f ((lam (k) (let (n 0) (lam (a b) ((rec r (i p q) (if (le i 0) (lam (c d) (add c x)) \
                (lam (c d) (sub d 2)))) n a b)))) 0 0)) (f x x 1)))";
    assert!(reads(term));
    assert_eq!(wide(term), Some(vec![3]));
}

/// A self call short of its chain is not a call the walk takes (only a saturated self call is one), so the term is not
/// read: the short-call rule fires there too (the scan lowers the `Rec`'s result node), and changes nothing.
#[test]
fn a_self_call_short_of_its_chain_is_not_read() {
    let term = |call: &str| format!("(lam (x) ((rec f (a b) (if (le a 0) b {call})) x 1))");
    assert_eq!(wide(&term("(f (sub a 1) b)")), Some(vec![2]));
    assert_eq!(wide(&term("(let (h (f (sub a 1))) (h b))")), None);
}
