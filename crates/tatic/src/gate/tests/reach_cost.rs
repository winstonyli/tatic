//! What the reading's walk costs (`gate/reach.rs`): the free indices of a node are merged once, a lambda occurrence pays
//! for the captures it holds, and a long chain of binders is peeled once, each against the walk budget.

use crate::lang::term::TermStore;

/// `d` lets that hand their parameter to the next (`((lam (p1) ..) p0)`), the innermost calling it with two arguments: a
/// chain of `d` nested lambdas, each holding all that is below it.
fn chain_term(d: usize) -> String {
    let mut body = format!("(add (p{d} x 1) 0)");
    for i in (0..d).rev() {
        body = format!("((lam (p{}) {body}) p{i})", i + 1);
    }
    format!("(lam (x) ((lam (p0) {body}) (lam (a b) (add a b))))")
}

/// The walk's cost (`reach::read_cost`) and the binders `peel_abs` looked at, on a thread that has the stack for a deep term.
fn read_costs(src: String) -> (Option<(usize, usize)>, usize) {
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(move || {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &src).unwrap();
            crate::jit::shape::PEEL_STEPS.set(0);
            let cost = crate::gate::reach::read_cost(&s, h).ok();
            (cost, crate::jit::shape::PEEL_STEPS.get())
        })
        .unwrap()
        .join()
        .unwrap()
}

/// What a lambda captures is merged once for each distinct node, not walked once for each lambda that holds the node: a chain of
/// `d` nested lambdas is read in a number of steps linear in `d` (the old walk of each body was `1.5 d^2` node visits,
/// 24 million at `d` = 4000, uncharged), at sizes where that took minutes.
#[test]
fn a_chain_of_nested_lambdas_merges_the_free_indices_of_each_node_once() {
    for d in [500, 2000, 8000] {
        let (cost, peeled) = read_costs(chain_term(d));
        let (memo, steps) = cost.expect("the chain is read");
        assert!((d..=4 * d + 16).contains(&memo), "d={d}: {memo} terms merged");
        // the scan's 2 d, its solver's 8 d, the walk's 2 d, and one step a level for the second capture each level's call holds
        assert!(steps <= 14 * d + 64, "d={d}: {steps} steps");
        assert!(peeled <= 6 * d + 64, "d={d}: {peeled} binders looked at");
    }
}

/// Captures are charged: a chain whose innermost body uses every parameter has lambda `i` capture `i` variables, `d^2 / 2`
/// slots for `d` levels that the reading would otherwise take uncharged, so it reads a hundred levels and declines past the budget.
#[test]
fn the_captures_a_chain_holds_are_charged_against_the_walk_budget() {
    let capall = |d: usize| {
        let mut sum = format!("p{d}");
        for i in (0..d).rev() {
            sum = format!("(add p{i} {sum})");
        }
        let mut body = sum;
        for i in (0..d).rev() {
            body = format!("((lam (p{}) {body}) p{i})", i + 1);
        }
        read_costs(format!("(lam (x) ((lam (p0) {body}) x))")).0
    };
    assert!(capall(100).is_some(), "a hundred levels of a hundred captures are read");
    assert!(capall(1000).is_none(), "half a million captures were read past the walk budget");
}

/// An occurrence of a lambda pays for its capture list itself, a step for each capture past the first: the merge is
/// memoized, so a second occurrence of the same lambda would otherwise copy and join its list uncharged. The count is
/// exact, so a charge dropped from `Slots::add` (or added twice) moves it.
#[test]
fn a_lambda_occurrence_is_charged_for_the_captures_it_holds() {
    let one = "(lam (y) (add a (add b (add c (add d y)))))";
    let steps = |src: String| read_costs(src).0.expect("read").1;
    let once = steps(format!("(lam (a b c d) ((lam (f) (f 1)) {one}))"));
    let twice = steps(format!("(lam (a b c d) ((lam (f g) (add (f 1) (g 2))) {one} {one}))"));
    let none = "(lam (y) (add y (add y (add y (add y y)))))";
    let once0 = steps(format!("(lam (a b c d) ((lam (f) (f 1)) {none}))"));
    let twice0 = steps(format!("(lam (a b c d) ((lam (f g) (add (f 1) (g 2))) {none} {none}))"));
    // over the closed lambda of the same size, the second occurrence costs six steps for reading its four captures in
    // the caller and three for holding them
    assert_eq!((twice - once) - (twice0 - once0), 9, "{once} {twice} {once0} {twice0}");
}

/// A lambda of `d` binders, called with one argument and returning the lambda that is left, is `peel`ed once, whole: the
/// binders looked at are linear in `d`, not `d^2` as a per-level count of the chain would be.
#[test]
fn a_lambda_of_many_binders_is_peeled_once() {
    for d in [500, 2000] {
        let mut body = "x".to_string();
        for i in (0..d).rev() {
            body = format!("(lam (a{i}) {body})");
        }
        let (cost, peeled) = read_costs(format!("(lam (x) ((lam (f) (f 1)) {body}))"));
        assert!(cost.is_some_and(|(_, steps)| steps <= 4 * d + 64), "d={d}: {cost:?}");
        assert!(peeled <= 4 * d + 64, "d={d}: {peeled} binders looked at");
    }
}
