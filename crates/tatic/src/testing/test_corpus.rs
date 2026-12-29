//! Terms only unit tests use, kept out of `samples` (which the demo, the
//! benches and the integration tests share). First, three `samples::source`
//! can't express: one with a free variable (the parser rejects unbound
//! names), one built programmatically past `spec_check::MAX_NODES`, and a
//! doubled DAG whose text is exponentially long. Then the shapes that unit
//! tests in several files share, as source.

use crate::testing::op;
use crate::support::samples::source;
use crate::lang::term::{Hash, TermStore};

/// `\n. if n == 777 then (\x. 0) v5 else 1`, with `v5` unbound: `eval`
/// fails with `UnboundVariable` at `n = 777`. Contracting the redex would
/// hide that, which is why the checker requires a closed source.
pub(crate) fn open_redex_probe(s: &mut TermStore) -> Hash {
    let (n, zero, one, magic, v5) = (s.var(0), s.lit(0), s.lit(1), s.lit(777), s.var(5));
    let cond = s.prim(op("eq"), n, magic);
    let k0 = s.abs(zero);
    let redex = s.app(k0, v5);
    let body = s.if_(cond, redex, one);
    s.abs(body)
}

/// `\n. (\x. n) BIG`, with `BIG` a closed lambda of more than `MAX_NODES`
/// nodes (a balanced sum of `MAX_NODES` distinct literals, so about twice
/// that, and shallow enough for the recursive passes). The one βv step
/// shrinks it far below the limit, but the checker rejects the source
/// itself for its size.
pub(crate) fn oversized_source_with_a_shrinking_step(s: &mut TermStore) -> Hash {
    fn sum(s: &mut TermStore, lo: i64, hi: i64) -> Hash {
        if hi - lo == 1 {
            return s.lit(lo);
        }
        let mid = lo + (hi - lo) / 2;
        let (a, b) = (sum(s, lo, mid), sum(s, mid, hi));
        s.prim(crate::testing::op("add"), a, b)
    }
    let big = sum(s, 0, crate::verify::spec_check::MAX_NODES as i64);
    let big = s.abs(big);
    let n = s.var(1);
    let k = s.abs(n);
    let r = s.app(k, big);
    s.abs(r)
}

/// `\x. t_d`, `t_0 = x`, `t_{i+1} = t_i + t_i`: d + 2 distinct nodes, 2^(d+1)
/// as a tree, so its source text is exponentially long.
pub(crate) fn doubling(s: &mut TermStore, d: u32) -> Hash {
    let mut t = s.var(0);
    for _ in 0..d {
        t = s.prim(crate::testing::op("add"), t, t);
    }
    s.abs(t)
}

// Shapes that unit tests in two or three files share, written as source.

/// `f` called at two arities, and nothing more: no single type fits it.
pub(crate) fn inconsistent_arity_parameter(s: &mut TermStore) -> Hash {
    source(s, "(lam (f) (add (f 1) (f 1 2)))")
}

/// A parameter called at two arities, given a 2-ary literal: `f 1 2` saturates
/// it, and the let-bound `f 1` then `2` is the same call curried. Both arms
/// are live (chosen by the parameter `p`) and typed, and both answer 3.
pub(crate) fn inconsistent_arity_saturating_instance(s: &mut TermStore) -> Hash {
    source(s, "(lam (p) (let (f (lam (a b) (add a b))) (if (lt 0 p) (f 1 2) (let (h (f 1)) (h 2)))))")
}

/// As `inconsistent_arity_saturating_instance`, but the live call is `f 1`
/// and the literal is 1-ary.
pub(crate) fn inconsistent_arity_under_applying_instance(s: &mut TermStore) -> Hash {
    source(s, "(let (f (lam (a) (add a 100))) (if (lt 1 0) (f 1 2) (f 1)))")
}

/// As `inconsistent_arity_saturating_instance`, with the literal capturing
/// the outer parameter `k`: the two arities are `f 1 2` and the let-bound
/// `f 1` then `2`; both arms are live (chosen by `k`) and typed, and answer
/// `k + 3`.
pub(crate) fn inconsistent_arity_capturing_instance(s: &mut TermStore) -> Hash {
    source(s, "(lam (k) (let (f (lam (a b) (add (add k a) b))) (if (lt 0 k) (f 1 2) (let (h (f 1)) (h 2)))))")
}

/// As `inconsistent_arity_saturating_instance`, with the literal chosen at
/// run time by an `if` on the outer parameter: the two arities are `f 1 2`
/// and the let-bound `f 1` then `2`; both arms are live (chosen by `pick`)
/// and typed, and answer alike (3 for `pick > 0`, -1 otherwise).
pub(crate) fn inconsistent_arity_runtime_chosen_instance(s: &mut TermStore) -> Hash {
    source(s, "(lam (pick) (let (f (if (lt 0 pick) (lam (a b) (add a b)) (lam (a b) (sub a b)))) (if (lt 0 pick) (f 1 2) (let (h (f 1)) (h 2)))))")
}

/// `twice_inc_5` with the 5 read from a parameter, so no fold reduces it to a literal. Its callee uses its parameter
/// once and first, so the specialiser substitutes the inner call and the module is one function; the term with a kept
/// callee (Goal 2's call target) is `twice_double_n`.
pub(crate) fn twice_inc_n(s: &mut TermStore) -> Hash {
    source(s, "(lam (n) ((let (f (lam (y) (add y 1))) (lam (x) (f (f x)))) n))")
}

/// `twice_inc_n` with a callee that uses its parameter twice: the outer call's operator argument is then not
/// substituted (the specialiser substitutes one used once and first), and the specialised module keeps the callee.
pub(crate) fn twice_double_n(s: &mut TermStore) -> Hash {
    source(s, "(lam (n) ((let (f (lam (y) (add y y))) (lam (x) (f (f x)))) n))")
}

/// `samples::tail_recursive_loop_with_pap_producing_root_self_call_arg` with a callee that uses its parameter twice
/// (`(and q q)`, which is `q`): the self-call argument stays a call to it, where the sample's is now substituted.
pub(crate) fn tail_loop_with_a_kept_callee(s: &mut TermStore) -> Hash {
    source(s, "(rec f (n) (if (le n 0) n (f ((let (a 0) (let (p a) (lam (q) (and q q)))) (sub n 1)))))")
}

/// `iterate` with one dead call site (`g x 999`, behind `1 < 0`) that
/// makes `g` inconsistently classified. Bare; applied, it is
/// `inconsistent_arity_loop_carried_parameter_loop`.
pub(crate) fn inconsistent_arity_iterate(s: &mut TermStore) -> Hash {
    source(s, "(rec f (n g x) (if (lt 1 0) (g x 999) (if (le n 0) x (f (sub n 1) g (g x)))))")
}

/// A loop that creates, in its self-call argument, a closure capturing its
/// closure-typed loop parameter `g`.
pub(crate) fn iterate_creating_a_closure_over_g(s: &mut TermStore) -> Hash {
    source(s, "(rec f (n g x) (if (le n 0) x (f (sub n 1) g (add (g x) (let (y x) (add (g y) 1))))))")
}

/// `factorial` bound by `let` and called at 10: a self-recursive
/// combinator used as a value.
pub(crate) fn let_bound_factorial_10(s: &mut TermStore) -> Hash {
    source(s, "(let (fact (rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))) (fact 10))")
}

/// A literal lambda whose body picks between two closures over `x`, applied
/// to `x`, its result passed to `\g. g 5`.
pub(crate) fn calls_a_capturing_closure_picked_by_if(s: &mut TermStore) -> Hash {
    source(s, "(lam (x) (let (g (let (x2 x) (if (lt 0 x2) (lam (y) (add x2 y)) (lam (y) (sub x2 y))))) (g 5)))")
}

/// A self-recursive combinator partially applied (one argument of two) and
/// completed through `\g. g 1`.
pub(crate) fn a_pap_of_a_self_recursive_combinator(s: &mut TermStore) -> Hash {
    source(s, "(let (g ((rec f (n acc) (if (le n 0) acc (f (sub n 1) (mul n acc)))) 3)) (g 1))")
}

/// As `a_pap_of_a_self_recursive_combinator`, with the combinator capturing
/// the outer parameter `z`.
pub(crate) fn a_pap_of_a_capturing_self_recursive_combinator(s: &mut TermStore) -> Hash {
    source(s, "(lam (z) (let (g ((rec f (n acc) (if (le n 0) acc (f (sub n 1) (add (mul n acc) z)))) 3)) (g 1)))")
}

/// `over_application_if_between_closures` with its three arguments as
/// parameters.
pub(crate) fn over_application_if_between_closures_of_params(s: &mut TermStore) -> Hash {
    source(s, "(lam (p q r) ((let (a p) (lam (b) (if (lt 0 a) (lam (c) (add (add a b) c)) (lam (c) (add (sub a b) c))))) q r))")
}

/// Held-out term A, written without sight of the generator: a two-parameter
/// non-tail recursion. g(1,1)=2, g(2,2)=8, g(3,2)=15, g(0,5)=5, g(4,0)=4.
pub(crate) fn held_out_a(s: &mut TermStore) -> Hash {
    source(s, "(rec g (a b) (if (le a 0) b (if (le b 0) a (add (g (sub a 1) b) (g a (sub b 1))))))")
}

/// Held-out term B, written without sight of the generator: a stride-2 tail
/// loop, acc := 3acc - k (old k). f 5 1 = -28, f 4 1 = -5, f 1 10 = 29,
/// f 0 9 = 9, f -7 3 = 3.
pub(crate) fn held_out_b(s: &mut TermStore) -> Hash {
    source(s, "(rec f (k acc) (if (le k 0) acc (f (sub k 2) (sub (mul acc 3) k))))")
}

/// `R2` and `R3` of the s3 tests' shorthand, replaced by their sources in parentheses.
pub(crate) fn expand_shorthand(src: &str) -> String {
    src.replace("R2", "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (mul n acc))))")
        .replace("R3", "(rec g (b c d) (if (le b 0) (add c d) (g (sub b 1) (add c 1) d)))")
}

/// Every shape of a `Rec` under-application the `Rec` expansion expands (spec D1): name, source, and the number of `Kind::Eta` steps in
/// its trace. An eta redex depends only on R and its arity, so the count is the number of distinct Rs, and two
/// expansions of one R share a step.
pub(crate) fn rec_expansions() -> Vec<(&'static str, String, usize)> {
    [
        ("value_argument", "(let (h (R2 3)) (h 1))", 1),
        ("computed_argument", "(lam (z) (let (h (R2 (add z 1))) (h 1)))", 1),
        ("capture", "(lam (z) (let (h ((rec f (n acc) (if (le n 0) (add acc z) (f (sub n 1) (mul n acc)))) 3)) (h 1)))", 1),
        (
            "capture_of_an_outer_rec_parameter",
            "((rec o (a b) (if (le a 0) (let (h ((rec f (n acc) (if (le n 0) (add acc b) (f (sub n 1) (mul n acc)))) a)) (h 1)) (o (sub a 1) b))) 2 7)",
            1,
        ),
        ("nested", "(let (h ((rec f (n acc) (if (le n 0) (let (k (R2 acc)) (k 2)) (f (sub n 1) (mul n acc)))) 3)) (h 1))", 2),
        ("closed_inner", "(let (h ((rec f (n acc) (if (le n 0) (add (let (k (R2 3)) (k 2)) acc) (f (sub n 1) (mul n acc)))) 3)) (h 1))", 2),
        ("r3_k1", "(let (h (R3 4)) (h 5 6))", 1),
        ("r3_k2", "(let (h (R3 4 5)) (h 6))", 1),
        ("k0_lambda_body", "(let (g (lam (u) R2)) (g 0 3 4))", 1),
        ("k0_inside_an_expansions_r", "(let (h ((rec f (n acc) (if (le n 0) (let (k R3) (k acc 1 2)) (f (sub n 1) (mul n acc)))) 3)) (h 1))", 2),
        (
            "k0_base_identity",
            "(lam (n) (let (g ((let (a (add n 1)) (let (k (rec f (b c) (if (le b 0) c (f (sub b 1) (add c a))))) k)) 5)) (g 9)))",
            1,
        ),
        ("k0_and_k1_of_one_rec", "((let (f R2) (lam (g) (add (f 1 2) (g 3)))) (R2 4))", 1),
        ("a_saturated_spine_beside_one", "(let (h (R2 2)) (add (h 1) (R3 3 4 5)))", 1),
    ]
    .into_iter()
    .map(|(name, src, etas)| (name, expand_shorthand(src), etas))
    .collect()
}

/// The loop of `closure_typed_loop_carried_parameter_loop` with a two-binder
/// step `\y z. y + z`, called as `g x 1` by the loop and, at one dead site
/// (`n < 0`, never for the counts used), as `g x` with the closure it returns applied: `g`
/// is called at two arities over a two-argument closure, so the gate's
/// reading gives the closure one parameter and `compile::build` nests its
/// calls. Pinned by `jit/tests.rs`,
/// `the_mixed_arity_closure_loop_installs_nested_through_the_gate`.
pub(crate) fn mixed_arity_closure_loop(s: &mut TermStore, iters: i64) -> Hash {
    source(
        s,
        &format!(
            "((rec f (n g x) (if (lt n 0) (let (k (g x)) (k 999)) (if (le n 0) x (f (sub n 1) g (g x 1))))) {iters} (lam (y z) (add y z)) 0)"
        ),
    )
}
