//! Terms only unit tests use, kept out of `samples` (which the demo, the
//! benches and the integration tests share). First, three `samples::source`
//! can't express: one with a free variable (the parser rejects unbound
//! names), one built programmatically past `spec_check::MAX_NODES`, and a
//! doubled DAG whose text is exponentially long. Then the shapes that unit
//! tests in several files share, as source.

use crate::support::samples::source;
use crate::lang::term::{Hash, TermStore};

/// `\n. if n == 777 then (\x. 0) v5 else 1`, with `v5` unbound: `eval`
/// fails with `UnboundVariable` at `n = 777`. Contracting the redex would
/// hide that, which is why the checker requires a closed source.
pub(crate) fn open_redex_probe(s: &mut TermStore) -> Hash {
    use crate::lang::term::PrimOp;
    let (n, zero, one, magic, v5) = (s.var(0), s.lit(0), s.lit(1), s.lit(777), s.var(5));
    let cond = s.prim(PrimOp::Eq, n, magic);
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
        s.prim(crate::lang::term::PrimOp::Add, a, b)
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
        t = s.prim(crate::lang::term::PrimOp::Add, t, t);
    }
    s.abs(t)
}

// Shapes that unit tests in two or three files share, written as source.

/// `f` called at two arities, and nothing more: no single type fits it.
pub(crate) fn inconsistent_arity_parameter(s: &mut TermStore) -> Hash {
    source(s, r"\f. f 1 + f 1 2")
}

/// A parameter called at two arities, given a 2-ary literal; the live call
/// (`f 1 2`) saturates it.
pub(crate) fn inconsistent_arity_saturating_instance(s: &mut TermStore) -> Hash {
    source(s, r"(\f. if 0 < 1 then f 1 2 else f 1) (\a b. a + b)")
}

/// As `inconsistent_arity_saturating_instance`, but the live call is `f 1`
/// and the literal is 1-ary.
pub(crate) fn inconsistent_arity_under_applying_instance(s: &mut TermStore) -> Hash {
    source(s, r"(\f. if 1 < 0 then f 1 2 else f 1) (\a. a + 100)")
}

/// As `inconsistent_arity_saturating_instance`, with the literal capturing
/// the outer parameter `k`.
pub(crate) fn inconsistent_arity_capturing_instance(s: &mut TermStore) -> Hash {
    source(s, r"\k. (\f. if 0 < 1 then f 1 2 else f 1) (\a b. k + a + b)")
}

/// As `inconsistent_arity_saturating_instance`, with the literal chosen at
/// run time by an `if` on the outer parameter.
pub(crate) fn inconsistent_arity_runtime_chosen_instance(s: &mut TermStore) -> Hash {
    source(s, r"\pick. (\f. if 0 < 1 then f 1 2 else f 1) (if 0 < pick then (\a b. a + b) else (\a b. a - b))")
}

/// `iterate` with one dead call site (`g x 999`, behind `1 < 0`) that
/// makes `g` inconsistently classified. Bare; applied, it is
/// `inconsistent_arity_loop_carried_parameter_loop`.
pub(crate) fn inconsistent_arity_iterate(s: &mut TermStore) -> Hash {
    source(s, "rec f n g x = if 1 < 0 then g x 999 else if n <= 0 then x else f (n - 1) g (g x)")
}

/// A loop that creates, in its self-call argument, a closure capturing its
/// closure-typed loop parameter `g`.
pub(crate) fn iterate_creating_a_closure_over_g(s: &mut TermStore) -> Hash {
    source(s, r"rec f n g x = if n <= 0 then x else f (n - 1) g (g x + (\y. g y + 1) x)")
}

/// `factorial` bound by `let` and called at 10: a self-recursive
/// combinator used as a value.
pub(crate) fn let_bound_factorial_10(s: &mut TermStore) -> Hash {
    source(s, "let fact = rec f n = if n <= 1 then 1 else n * f (n - 1) in fact 10")
}

/// A literal lambda whose body picks between two closures over `x`, applied
/// to `x`, its result passed to `\g. g 5`.
pub(crate) fn calls_a_capturing_closure_picked_by_if(s: &mut TermStore) -> Hash {
    source(s, r"\x. (\g. g 5) ((\x. if 0 < x then (\y. x + y) else (\y. x - y)) x)")
}

/// A self-recursive combinator partially applied (one argument of two) and
/// completed through `\g. g 1`.
pub(crate) fn a_pap_of_a_self_recursive_combinator(s: &mut TermStore) -> Hash {
    source(s, r"(\g. g 1) ((rec f n acc = if n <= 0 then acc else f (n - 1) (n * acc)) 3)")
}

/// As `a_pap_of_a_self_recursive_combinator`, with the combinator capturing
/// the outer parameter `z`.
pub(crate) fn a_pap_of_a_capturing_self_recursive_combinator(s: &mut TermStore) -> Hash {
    source(s, r"\z. (\g. g 1) ((rec f n acc = if n <= 0 then acc else f (n - 1) (n * acc + z)) 3)")
}

/// `over_application_if_between_closures` with its three arguments as
/// parameters.
pub(crate) fn over_application_if_between_closures_of_params(s: &mut TermStore) -> Hash {
    source(s, r"\p q r. (\a b. if 0 < a then (\c. a + b + c) else (\c. a - b + c)) p q r")
}

/// Held-out term A, written without sight of the generator: a two-parameter
/// non-tail recursion. g(1,1)=2, g(2,2)=8, g(3,2)=15, g(0,5)=5, g(4,0)=4.
pub(crate) fn held_out_a(s: &mut TermStore) -> Hash {
    source(s, "rec g a b = if a <= 0 then b else if b <= 0 then a else g (a - 1) b + g a (b - 1)")
}

/// Held-out term B, written without sight of the generator: a stride-2 tail
/// loop, acc := 3acc - k (old k). f 5 1 = -28, f 4 1 = -5, f 1 10 = 29,
/// f 0 9 = 9, f -7 3 = 3.
pub(crate) fn held_out_b(s: &mut TermStore) -> Hash {
    source(s, "rec f k acc = if k <= 0 then acc else f (k - 2) ((acc * 3) - k)")
}

/// `R2` and `R3` of the s3 tests' shorthand, replaced by their sources in parentheses.
pub(crate) fn expand_shorthand(src: &str) -> String {
    src.replace("R2", "(rec f n acc = if n <= 0 then acc else f (n - 1) (n * acc))")
        .replace("R3", "(rec g b c d = if b <= 0 then c + d else g (b - 1) (c + 1) d)")
}

/// Every shape of a `Rec` under-application curry expands (spec D1): name, source, and the number of `Step::Eta` in
/// curry's trace. An eta redex depends only on R and its arity, so the count is the number of distinct Rs, and two
/// expansions of one R share a step.
pub(crate) fn rec_expansions() -> Vec<(&'static str, String, usize)> {
    [
        ("value_argument", r"(\h. h 1) (R2 3)", 1),
        ("computed_argument", r"\z. (\h. h 1) (R2 (z + 1))", 1),
        ("capture", r"\z. (\h. h 1) ((rec f n acc = if n <= 0 then acc + z else f (n - 1) (n * acc)) 3)", 1),
        (
            "capture_of_an_outer_rec_parameter",
            r"(rec o a b = if a <= 0 then (\h. h 1) ((rec f n acc = if n <= 0 then acc + b else f (n - 1) (n * acc)) a) else o (a - 1) b) 2 7",
            1,
        ),
        ("nested", r"(\h. h 1) ((rec f n acc = if n <= 0 then (\k. k 2) (R2 acc) else f (n - 1) (n * acc)) 3)", 2),
        ("closed_inner", r"(\h. h 1) ((rec f n acc = if n <= 0 then (\k. k 2) (R2 3) + acc else f (n - 1) (n * acc)) 3)", 2),
        ("r3_k1", r"(\h. h 5 6) (R3 4)", 1),
        ("r3_k2", r"(\h. h 6) (R3 4 5)", 1),
        ("k0_lambda_body", r"(\g. g 0 3 4) (\u. R2)", 1),
        ("k0_inside_an_expansions_r", r"(\h. h 1) ((rec f n acc = if n <= 0 then (\k. k acc 1 2) R3 else f (n - 1) (n * acc)) 3)", 2),
        (
            "k0_base_identity",
            r"\n. (\g. g 9) ((\a. (\k. k) (rec f b c = if b <= 0 then c else f (b - 1) (c + a))) (n + 1) 5)",
            1,
        ),
        ("k0_and_k1_of_one_rec", r"(\f g. f 1 2 + g 3) R2 (R2 4)", 1),
        ("a_saturated_spine_beside_one", r"(\h. h 1 + R3 3 4 5) (R2 2)", 1),
    ]
    .into_iter()
    .map(|(name, src, etas)| (name, expand_shorthand(src), etas))
    .collect()
}
