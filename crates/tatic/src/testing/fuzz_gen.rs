//! The random-term generators of `tests/compile_fuzz.rs`, shared with the lib's own tests: the integration test
//! includes this file with `#[path]`, and `testing.rs` declares it, so both read `tatic::` paths (the lib has
//! `extern crate self as tatic;` under `cfg(test)`). Each side uses a subset of the generators.
#![allow(dead_code)]

use tatic::lang::term::{Hash, PrimOp, TermStore};
use tatic_rng::SplitMix64 as Rng;

pub const MAX_LIT: i64 = 50;

/// The operators the generators draw, the one place the lists live. `pinned()` is what the pinned tests draw: their
/// draws depend on these lists and their order. `every_safe()` is every row of the operator table (`PrimOp::all`) that
/// cannot trap, with a comparison drawn where a value is wanted too.
pub struct Ops {
    /// Drawn where an `Int` value is wanted: `gen_expr`'s operator node and the recursions' accumulators.
    pub arith: Vec<PrimOp>,
    /// Drawn for an `if` condition (`gen_cond`).
    pub cmp: Vec<PrimOp>,
}

impl Ops {
    pub fn pinned() -> Ops {
        let named = |ns: [&str; 3]| ns.map(|n| PrimOp::named(n).unwrap()).to_vec();
        Ops { arith: named(["add", "sub", "mul"]), cmp: named(["lt", "le", "eq"]) }
    }

    /// Every operator but `div` and `mod`, which trap on a zero divisor: a trap `Err`s on both readings and still
    /// "agrees", so drawing it is noise unrelated to what these fuzzers chase (closure and capture indexing), and it
    /// would skew generation toward hitting it. `arith` holds the comparisons as well.
    pub fn every_safe() -> Ops {
        let safe: Vec<PrimOp> = PrimOp::all().into_iter().filter(|o| !["div", "mod"].contains(&o.name())).collect();
        let cmp = safe.iter().copied().filter(|o| ["lt", "le", "eq", "lt_u"].contains(&o.name())).collect();
        Ops { arith: safe, cmp }
    }

    /// The names of `arith` and `cmp` together, for a test to count what was drawn.
    pub fn all_ops(&self) -> Vec<PrimOp> {
        let mut v = self.arith.clone();
        for o in &self.cmp {
            if !v.contains(o) {
                v.push(*o);
            }
        }
        v
    }
}

pub fn random_arith_op(rng: &mut Rng, ops: &Ops) -> PrimOp {
    ops.arith[rng.below(ops.arith.len() as u32) as usize]
}

pub fn random_cmp_op(rng: &mut Rng, ops: &Ops) -> PrimOp {
    ops.cmp[rng.below(ops.cmp.len() as u32) as usize]
}

pub fn gen_leaf(rng: &mut Rng, s: &mut TermStore, scope: u32) -> Hash {
    if scope > 0 && rng.below(2) == 0 {
        s.var(rng.below(scope))
    } else {
        s.lit(rng.i64_range(-MAX_LIT, MAX_LIT))
    }
}

pub fn gen_cond(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32, ops: &Ops) -> Hash {
    let a = gen_expr(rng, s, scope, fuel, ops);
    let b = gen_expr(rng, s, scope, fuel, ops);
    let op = random_cmp_op(rng, ops);
    s.prim(op, a, b)
}

/// Generates an `Int`-valued expression, referencing any of `scope` bound
/// variables (`Var(0..scope)` all valid), using up to `fuel` further
/// levels of structure. Always denotes an `Int` on both readings --
/// `gen_closure_block` never leaves a bare closure value where an `Int`
/// is expected.
pub fn gen_expr(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32, ops: &Ops) -> Hash {
    if fuel == 0 || rng.below(3) == 0 {
        return gen_leaf(rng, s, scope);
    }
    match rng.below(5) {
        0 => {
            let a = gen_expr(rng, s, scope, fuel - 1, ops);
            let b = gen_expr(rng, s, scope, fuel - 1, ops);
            let op = random_arith_op(rng, ops);
            s.prim(op, a, b)
        }
        1 => {
            let c = gen_cond(rng, s, scope, fuel - 1, ops);
            let t = gen_expr(rng, s, scope, fuel - 1, ops);
            let e = gen_expr(rng, s, scope, fuel - 1, ops);
            s.if_(c, t, e)
        }
        2 | 3 => gen_closure_block(rng, s, scope, fuel - 1, ops),
        _ => gen_over_application_block(rng, s, scope, fuel - 1, ops),
    }
}

/// Builds a nested lambda (arity 1 or 2, capturing freely from `scope`),
/// then fully resolves it back to an `Int`: either a direct, fully
/// saturated call, or -- when under-applied -- completed through a
/// wrapper (`\g y1..yk. g(y1,...,yk)`) that calls the resulting partial
/// closure with the remaining arguments, exercising the compile-time
/// partial-application desugaring the same way. Either way the result is
/// always a plain `Int`, safe to embed anywhere `gen_expr` is used.
pub fn gen_closure_block(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32, ops: &Ops) -> Hash {
    let inner_arity = 1 + rng.below(2); // 1 or 2
    let inner_scope = scope + inner_arity;
    let inner_body = gen_expr(rng, s, inner_scope, fuel, ops);
    let mut inner = inner_body;
    for _ in 0..inner_arity {
        inner = s.abs(inner);
    }

    let supplied = rng.below(inner_arity + 1); // 0..=inner_arity
    let mut applied = inner;
    for _ in 0..supplied {
        let arg = gen_expr(rng, s, scope, fuel, ops);
        applied = s.app(applied, arg);
    }

    if supplied == inner_arity {
        return applied; // fully applied directly -- an ordinary Int result
    }

    let remaining = inner_arity - supplied;
    let mut remaining_args = Vec::new();
    for _ in 0..remaining {
        remaining_args.push(gen_expr(rng, s, scope, fuel, ops));
    }

    // caller = \g y1..yk. g(y1,...,yk) -- arity 1+remaining, binds nothing
    // captured of its own (Abs is unlabeled, so the wrapping order below
    // doesn't matter, only the count and the indices the body was built
    // against): g = Var(remaining) [outermost/first-applied], y_i (1-based)
    // = Var(remaining - i).
    let g_var = s.var(remaining);
    let mut call_g = g_var;
    for i in 0..remaining {
        let y_i = s.var(remaining - 1 - i);
        call_g = s.app(call_g, y_i);
    }
    let mut caller = call_g;
    for _ in 0..(1 + remaining) {
        caller = s.abs(caller);
    }

    let mut call_caller = s.app(caller, applied);
    for r in remaining_args {
        call_caller = s.app(call_caller, r);
    }
    call_caller
}

/// Builds a literal lambda (arity 1 or 2) whose own body, once saturated,
/// resolves to a *further* closure -- an `If` between two literal lambdas
/// of the same arity, the only shape `shape::peel` can't already fold
/// into one flat combinator (see `lower_wat.rs`'s "Over-application"
/// docs) -- then over-applies it with exactly that closure's own arity of
/// extra arguments, exercising compile.rs's over-application dispatch
/// (the root returns a `Clo`) on a genuinely well-typed term, distinct from
/// `gen_over_applied`'s own ill-typed, arithmetic-bodied terms in
/// `compile_rejects_out_of_scope_terms_cleanly`. Both inner closures may
/// capture from the root's own parameters, not just the outer `scope`,
/// matching `gen_closure_block`'s own capturing convention. Always
/// resolves to a plain `Int`, safe to embed anywhere `gen_expr` is used.
pub fn gen_over_application_block(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32, ops: &Ops) -> Hash {
    let root_arity = 1 + rng.below(2); // 1 or 2
    let extra_arity = 1 + rng.below(2); // 1 or 2
    let inner_scope = root_arity + extra_arity;

    let inner_body1 = gen_expr(rng, s, inner_scope, fuel, ops);
    let mut closure1 = inner_body1;
    for _ in 0..extra_arity {
        closure1 = s.abs(closure1);
    }

    let inner_body2 = gen_expr(rng, s, inner_scope, fuel, ops);
    let mut closure2 = inner_body2;
    for _ in 0..extra_arity {
        closure2 = s.abs(closure2);
    }

    let cond = gen_cond(rng, s, root_arity, fuel, ops);
    let root_body = s.if_(cond, closure1, closure2);
    let mut root = root_body;
    for _ in 0..root_arity {
        root = s.abs(root);
    }

    let mut applied = root;
    for _ in 0..(root_arity + extra_arity) {
        let arg = gen_expr(rng, s, scope, fuel, ops);
        applied = s.app(applied, arg);
    }
    applied
}

/// `\x1..xn. gen_expr(...)` -- not self-recursive, arity 1 or 2.
pub fn gen_non_recursive(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> (Hash, usize) {
    let arity = 1 + rng.below(2) as usize;
    let body = gen_expr(rng, s, arity as u32, 3, ops);
    let mut term = body;
    for _ in 0..arity {
        term = s.abs(term);
    }
    (term, arity)
}

/// `rec f n acc = if n <= 0 then acc else f(n - 1, acc OP payload)` --
/// tail-recursive (loop/br in compile.rs), 2-ary. `payload` can reference
/// both `n` and `acc`, and may itself contain closure blocks capturing
/// either.
pub fn gen_tail_recursive(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> (Hash, usize) {
    gen_tail_recursive_with(rng, s, ops, |rng, s| gen_expr(rng, s, 2, 3, ops))
}

/// `gen_tail_recursive`, with `payload` (over `n` = `Var(1)` and `acc` =
/// `Var(0)`) generated by the caller.
pub fn gen_tail_recursive_with(rng: &mut Rng, s: &mut TermStore, ops: &Ops, payload: impl FnOnce(&mut Rng, &mut TermStore) -> Hash) -> (Hash, usize) {
    let n = s.var(1);
    let zero = s.lit(0);
    let cond = s.prim(PrimOp::named("le").unwrap(), n, zero);
    let base = s.var(0);
    let n2 = s.var(1);
    let one = s.lit(1);
    let n_minus_1 = s.prim(PrimOp::named("sub").unwrap(), n2, one);
    let f = s.var(2);
    let payload = payload(rng, s);
    let op = random_arith_op(rng, ops);
    let acc2 = s.var(0);
    let new_acc = s.prim(op, acc2, payload);
    let rec_call = s.app2(f, n_minus_1, new_acc);
    let body = s.if_(cond, base, rec_call);
    let inner = s.abs(body);
    let abs = s.abs(inner);
    (s.rec(abs), 2)
}

/// `rec f n = if n <= 0 then base else payload OP f(n - 1)` -- genuinely
/// non-tail (an ordinary Wasm `call`, not a loop), 1-ary. `payload` (and
/// `base`) can reference `n` and may contain closure blocks capturing
/// it -- exercises a self-recursive combinator that also captures
/// something from its own scope, the exact shape a real bug was found in
/// (`compile_var_read`'s, now `build_read`'s, capture-slot formula didn't match `free_vars`'s
/// for a self-recursive function with a genuine outward capture).
pub fn gen_non_tail_recursive(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> (Hash, usize) {
    gen_non_tail_recursive_with(rng, s, ops, |rng, s| gen_expr(rng, s, 1, 3, ops))
}

/// `gen_non_tail_recursive`, with `payload` (over `n` = `Var(0)`)
/// generated by the caller.
pub fn gen_non_tail_recursive_with(rng: &mut Rng, s: &mut TermStore, ops: &Ops, payload: impl FnOnce(&mut Rng, &mut TermStore) -> Hash) -> (Hash, usize) {
    let n = s.var(0);
    let zero = s.lit(0);
    let cond = s.prim(PrimOp::named("le").unwrap(), n, zero);
    let base = gen_expr(rng, s, 1, 2, ops);
    let n2 = s.var(0);
    let one = s.lit(1);
    let n_minus_1 = s.prim(PrimOp::named("sub").unwrap(), n2, one);
    let f = s.var(1);
    let rec_call = s.app(f, n_minus_1);
    let payload = payload(rng, s);
    let op = random_arith_op(rng, ops);
    let else_branch = s.prim(op, payload, rec_call);
    let body = s.if_(cond, base, else_branch);
    let abs = s.abs(body);
    (s.rec(abs), 1)
}

/// `rec f g n x = if n <= 0 then x else f(g, n-1, (g x) OP payload)`,
/// wrapped as `\n2 x2. it(g_init, n2, x2)` -- `g_init` (a fresh,
/// non-capturing `\y. ...`) baked in as the initial closure-typed
/// loop-carried parameter, since there's no way to hand a real `Clo`
/// value in through a plain-`i64` arg the way `n2`/`x2` are.
///
/// This is a recursion *signature* `gen_tail_recursive` never produces
/// (always `(n, acc)`, no closure-typed formal parameter at all), so it's
/// the only generator here that exercises `call_indirect` on a
/// loop-carried closure parameter every iteration -- and, since `payload`
/// can itself be a `gen_closure_block`, sometimes combines that with a
/// *second*, independently created-and-called closure inside the same
/// self-call argument, a shape nothing else here produces either.
///
/// Returns the wrapped, runnable term (`Hash`, arity 2) and its arity. The gate reads
/// the wrapped term itself, so whether the JIT installs it (`is_kernel_verified`) is the
/// check, below.
pub fn gen_closure_typed_recursive(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> (Hash, usize) {
    let x = s.var(0);
    let n = s.var(1);
    let g = s.var(2);
    let payload = gen_expr(rng, s, 2, 2, ops); // scope: x=Var(0), n=Var(1) -- g excluded, it's Clo-typed
    let op = random_arith_op(rng, ops);
    let gx = s.app(g, x);
    let new_x = s.prim(op, gx, payload);
    let zero = s.lit(0);
    let cond = s.prim(PrimOp::named("le").unwrap(), n, zero);
    let one = s.lit(1);
    let n_minus_1 = s.prim(PrimOp::named("sub").unwrap(), n, one);
    let f = s.var(3);
    let f_g = s.app(f, g);
    let f_g_n1 = s.app(f_g, n_minus_1);
    let rec_call = s.app(f_g_n1, new_x);
    let body = s.if_(cond, x, rec_call);
    let x_abs = s.abs(body);
    let n_abs = s.abs(x_abs);
    let g_abs = s.abs(n_abs);
    let it = s.rec(g_abs);

    // g_init = \y. gen_expr(...) -- non-capturing, matching the `inc` used
    // by benches::closure_typed_loop_carried_parameter_loop and
    // jit::tests::a_closure_typed_loop_carried_parameter_compiles_and_is_kernel_verified.
    let g_body = gen_expr(rng, s, 1, 2, ops);
    let g_init = s.abs(g_body);

    let n2 = s.var(1);
    let x2 = s.var(0);
    let g_n2 = s.app(it, g_init);
    let g_n2_n2 = s.app(g_n2, n2);
    let top_body = s.app(g_n2_n2, x2);
    let x2_abs = s.abs(top_body);
    let top = s.abs(x2_abs);
    (top, 2)
}

/// The term, its arity, and whether it is a closure-typed loop-carried parameter recursion.
pub fn gen_program(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> (Hash, usize, bool) {
    match rng.below(4) {
        0 => {
            let (h, arity) = gen_non_recursive(rng, s, ops);
            (h, arity, false)
        }
        1 => {
            let (h, arity) = gen_tail_recursive(rng, s, ops);
            (h, arity, false)
        }
        2 => {
            let (h, arity) = gen_non_tail_recursive(rng, s, ops);
            (h, arity, false)
        }
        _ => {
            let (h, arity) = gen_closure_typed_recursive(rng, s, ops);
            (h, arity, true)
        }
    }
}

/// A literal lambda (arity 1 or 2, an arbitrary `gen_expr`-generated body)
/// applied to more arguments than its own arity. `compile.rs` now compiles
/// this shape (see its module docs: a saturated call whose own result is
/// dispatched through `call_indirect`, exactly like calling a closure-typed
/// variable) -- but `gen_expr`'s bodies are always plain arithmetic, never
/// a further closure, so every term this generates is genuinely ill-typed
/// (over-applying an `Int`), still outside what compile.rs can *correctly*
/// compile even though `try_compile` itself no longer rejects the shape
/// outright. Used by `over_applied_ill_typed_terms_still_agree_with_the_interpreter`
/// to confirm `jit.rs`'s typing gate declines exactly this case and falls
/// back to the interpreter, rather than by
/// `compile_rejects_out_of_scope_terms_cleanly` (which is about `try_compile`
/// alone).
pub fn gen_over_applied(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> Hash {
    let arity = 1 + rng.below(2);
    let body = gen_expr(rng, s, arity, 2, ops);
    let mut lit = body;
    for _ in 0..arity {
        lit = s.abs(lit);
    }
    let extra = 1 + rng.below(2);
    let mut applied = lit;
    for _ in 0..(arity + extra) {
        let arg = s.lit(rng.i64_range(-MAX_LIT, MAX_LIT));
        applied = s.app(applied, arg);
    }
    applied
}

/// `\f. f(a_1..a_k1) OP f(b_1..b_k2)`, `k1 != k2` -- a parameter called
/// with inconsistent arities at two different call sites in the same
/// function. `f` is left as a genuinely free parameter here (not baked
/// in via an enclosing application to a concrete literal lambda), so
/// whatever value it's called with at runtime is essentially always
/// "garbage" as a closure -- this generator is for
/// `inconsistently_called_parameters_still_agree_with_the_interpreter`'s
/// own soundness check (jit.rs's verification/fallback still agrees with
/// the interpreter), not for anything claiming to be well-typed. See
/// `compile::tests` for hand-built, well-typed, runnable versions of this
/// same shape (bound to a real literal lambda, with only one of the two
/// call sites ever actually reached at runtime).
pub fn gen_inconsistent_arity(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> Hash {
    let k1 = 1 + rng.below(2);
    let k2 = k1 + 1 + rng.below(2); // always different from k1
    let f1 = s.var(0);
    let mut call1 = f1;
    for _ in 0..k1 {
        let arg = s.lit(rng.i64_range(-MAX_LIT, MAX_LIT));
        call1 = s.app(call1, arg);
    }
    let f2 = s.var(0);
    let mut call2 = f2;
    for _ in 0..k2 {
        let arg = s.lit(rng.i64_range(-MAX_LIT, MAX_LIT));
        call2 = s.app(call2, arg);
    }
    let op = random_arith_op(rng, ops);
    let body = s.prim(op, call1, call2);
    s.abs(body)
}

/// `\x1..xn. Var(k)` with `k` clearly beyond `n` -- genuinely unbound (no
/// enclosing scope at all, since this term *is* the whole top-level
/// entry point), not a capture of anything.
pub fn gen_unbound_variable(rng: &mut Rng, s: &mut TermStore) -> Hash {
    let arity = 1 + rng.below(2);
    let out_of_range = arity + 1 + rng.below(3);
    let unbound = s.var(out_of_range);
    let mut term = unbound;
    for _ in 0..arity {
        term = s.abs(term);
    }
    term
}

/// The one input the off-sample branch below is taken at. `jit.rs`'s
/// `SAMPLE_ARGS` (and the pairs and rotations it builds from them) never
/// reach it, so `verify()` can't see what that branch does.
pub const OFF_SAMPLE: i64 = 777;

/// A literal or one of the `scope` enclosing parameters, which sit at
/// `Var(skip..skip + scope)` under `skip` further binders.
pub fn gen_outer_leaf(rng: &mut Rng, s: &mut TermStore, skip: u32, scope: u32) -> Hash {
    if rng.below(2) == 0 {
        s.var(skip + rng.below(scope))
    } else {
        s.lit(rng.i64_range(-MAX_LIT, MAX_LIT))
    }
}

/// An expression that goes wrong, one of four ways. The first three are
/// ill-typed, so `eval` fails on them: a closure where an `Int` is
/// expected, an `Int` called, and a lambda over-applied. The fourth is
/// well typed but passes a two-argument closure where `g` is only ever
/// called with one (docs/related-work/ §40):
///
/// ```text
/// (\g. (\k. k e1) (g a) + (\k. k e2) (g b)) (\x. \y. body)
/// ```
///
/// where `body` captures a parameter, so the specialiser keeps `g` (used
/// twice) abstract. `eval` gives an `Int`; the compiled fragment traps.
pub fn gen_goes_wrong(rng: &mut Rng, s: &mut TermStore, scope: u32, ops: &Ops) -> (Hash, usize) {
    let kind = rng.below(WRONG_KINDS.len() as u32) as usize;
    let h = match kind {
        0 => {
            let body = gen_expr(rng, s, scope + 1, 1, ops);
            let clo = s.abs(body);
            let e = gen_expr(rng, s, scope, 1, ops);
            let op = random_arith_op(rng, ops);
            if rng.below(2) == 0 { s.prim(op, clo, e) } else { s.prim(op, e, clo) }
        }
        1 => {
            // A parameter, since `compile.rs` rejects any other head that
            // isn't a lambda (`Shape::OtherCall`) and the gate never sees it.
            let f = s.var(rng.below(scope));
            let a = gen_expr(rng, s, scope, 1, ops);
            s.app(f, a)
        }
        2 => {
            let body = gen_expr(rng, s, scope + 1, 1, ops);
            let lam = s.abs(body);
            let a = gen_expr(rng, s, scope, 1, ops);
            let b = gen_expr(rng, s, scope, 1, ops);
            let once = s.app(lam, a);
            s.app(once, b)
        }
        _ => {
            // Under `\g` (Var(0)); inside each `\k`, `k` is Var(0) and `g` Var(1).
            let half = |rng: &mut Rng, s: &mut TermStore| {
                let k = s.var(0);
                let e = gen_outer_leaf(rng, s, 2, scope);
                let ke = s.app(k, e);
                let apply_e = s.abs(ke);
                let g = s.var(0);
                let a = gen_outer_leaf(rng, s, 1, scope);
                let ga = s.app(g, a);
                s.app(apply_e, ga)
            };
            let l = half(rng, s);
            let r = half(rng, s);
            let op = random_arith_op(rng, ops);
            let sum = s.prim(op, l, r);
            let wrap = s.abs(sum);
            // Under `\x. \y.`: `y` is Var(0), `x` Var(1), parameters from Var(2).
            let e = gen_expr(rng, s, scope + 2, 1, ops);
            let captured = s.var(2 + rng.below(scope));
            let body = s.prim(PrimOp::named("add").unwrap(), e, captured);
            let y = s.abs(body);
            let clo = s.abs(y);
            s.app(wrap, clo)
        }
    };
    (h, kind)
}

/// `gen_goes_wrong`'s kinds, in order.
pub const WRONG_KINDS: [&str; 4] = ["closure as Int", "Int called", "over-applied", "wrong arity"];

/// Where `gen_wrong_off_sample` puts its guarded branch.
pub const HOSTS: [&str; 4] = ["function", "tail loop", "non-tail recursion", "called parameter"];

/// `if x == OFF_SAMPLE then <goes wrong> else <gen_expr>`, over `scope`
/// parameters of which `x` is `Var(x)`, placed in one of three hosts: the
/// body of `\x1..xn.`, or the per-iteration payload of
/// `gen_tail_recursive`'s loop or `gen_non_tail_recursive`'s recursion. In
/// the last two, `x` is the counter, so the bad branch runs once the
/// counter reaches `OFF_SAMPLE` on its way down.
///
/// The fourth host is `\x1. \x2. if x2 == OFF_SAMPLE then x1 a else e`,
/// with `a` and `e` over `x2` alone, so `x1` is only ever called. The
/// other hosts almost always use a called parameter as an `Int` somewhere
/// too, and then no proof exists. Here a called parameter reaches the JIT, which
/// is always called with `Int`s, and `typing::well_typed` (F3) declines it as ill-typed
/// (docs/related-work/ §41).
///
/// Returns the term, its arity, and indices into `HOSTS` and
/// `WRONG_KINDS`.
pub fn gen_wrong_off_sample(rng: &mut Rng, s: &mut TermStore, ops: &Ops) -> (Hash, usize, usize, usize) {
    let mut kind = 0;
    let mut guarded = |rng: &mut Rng, s: &mut TermStore, scope: u32, x: u32| {
        let xv = s.var(x);
        let k = s.lit(OFF_SAMPLE);
        let cond = s.prim(PrimOp::named("eq").unwrap(), xv, k);
        let wrong;
        (wrong, kind) = gen_goes_wrong(rng, s, scope, ops);
        let fine = gen_expr(rng, s, scope, 3, ops);
        s.if_(cond, wrong, fine)
    };
    let host = rng.below(HOSTS.len() as u32) as usize;
    let (h, arity) = match host {
        0 => {
            let arity = 1 + rng.below(2);
            let x = rng.below(arity);
            let mut term = guarded(rng, s, arity, x);
            for _ in 0..arity {
                term = s.abs(term);
            }
            (term, arity as usize)
        }
        1 => gen_tail_recursive_with(rng, s, ops, |rng, s| guarded(rng, s, 2, 1)),
        2 => gen_non_tail_recursive_with(rng, s, ops, |rng, s| guarded(rng, s, 1, 0)),
        _ => {
            kind = 1;
            let (x1, x2, k) = (s.var(1), s.var(0), s.lit(OFF_SAMPLE));
            let cond = s.prim(PrimOp::named("eq").unwrap(), x2, k);
            let a = gen_expr(rng, s, 1, 1, ops);
            let wrong = s.app(x1, a);
            let fine = gen_expr(rng, s, 1, 3, ops);
            let body = s.if_(cond, wrong, fine);
            let inner = s.abs(body);
            (s.abs(inner), 2)
        }
    };
    (h, arity, host, kind)
}

/// An Int-valued expression over `scope` variables that is full of βv
/// redexes: literal lambdas applied to values (literals, variables,
/// closed or capturing lambdas), two-argument spines, and redexes whose
/// argument is not a value (which must stay put). `Div`/`Mod` are
/// included so errors are exercised. There's no `Rec` and every applied
/// lambda is fresh, so every term terminates.
pub fn gen_redex_rich(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32) -> Hash {
    gen_redex_rich_with(rng, s, scope, fuel, &redex_rich_ops())
}

/// The operators `gen_redex_rich` draws: its draws depend on this list and its order.
pub fn redex_rich_ops() -> [PrimOp; 6] {
    ["add", "sub", "mul", "div", "mod", "lt"].map(|n| PrimOp::named(n).unwrap())
}

/// `gen_redex_rich` drawing its operators from `ops` (`PrimOp::all()` for every row of the operator table).
pub fn gen_redex_rich_with(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32, ops: &[PrimOp]) -> Hash {
    let leaf = |rng: &mut Rng, s: &mut TermStore| {
        if scope > 0 && rng.below(2) == 0 { s.var(rng.below(scope)) } else { s.lit(rng.i64_range(-3, MAX_LIT)) }
    };
    if fuel == 0 {
        return leaf(rng, s);
    }
    match rng.below(8) {
        0 => leaf(rng, s),
        1 => {
            let op = ops[rng.below(ops.len() as u32) as usize];
            let a = gen_redex_rich_with(rng, s, scope, fuel - 1, ops);
            let b = gen_redex_rich_with(rng, s, scope, fuel - 1, ops);
            s.prim(op, a, b)
        }
        2 => {
            let c = gen_redex_rich_with(rng, s, scope, fuel - 1, ops);
            let t = gen_redex_rich_with(rng, s, scope, fuel - 1, ops);
            let e = gen_redex_rich_with(rng, s, scope, fuel - 1, ops);
            s.if_(c, t, e)
        }
        3 => {
            // (\x. e) v, with v a leaf.
            let body = gen_redex_rich_with(rng, s, scope + 1, fuel - 1, ops);
            let lam = s.abs(body);
            let v = leaf(rng, s);
            s.app(lam, v)
        }
        4 => {
            // (\x. e) a, with a not necessarily a value.
            let body = gen_redex_rich_with(rng, s, scope + 1, fuel - 1, ops);
            let lam = s.abs(body);
            let a = gen_redex_rich_with(rng, s, scope, fuel - 1, ops);
            s.app(lam, a)
        }
        5 => {
            // (\g. g e1 + e2) (\y. e3): a closure argument, called once,
            // possibly capturing. Inside \g, Var(0) is g.
            let g = s.var(0);
            let e1 = gen_redex_rich_with(rng, s, scope + 1, fuel - 1, ops);
            let call = s.app(g, e1);
            let e2 = gen_redex_rich_with(rng, s, scope + 1, fuel - 1, ops);
            let body = s.prim(PrimOp::named("add").unwrap(), call, e2);
            let lam = s.abs(body);
            let fbody = gen_redex_rich_with(rng, s, scope + 1, fuel - 1, ops);
            let f = s.abs(fbody);
            s.app(lam, f)
        }
        6 => {
            // (\a b. e) v1 v2
            let body = gen_redex_rich_with(rng, s, scope + 2, fuel - 1, ops);
            let inner = s.abs(body);
            let lam = s.abs(inner);
            let (v1, v2) = (leaf(rng, s), leaf(rng, s));
            s.app2(lam, v1, v2)
        }
        _ => {
            // (\a b. e) v1: a partial application, then applied to v2 via a caller.
            let body = gen_redex_rich_with(rng, s, scope + 2, fuel - 1, ops);
            let inner = s.abs(body);
            let add_like = s.abs(inner);
            let v1 = leaf(rng, s);
            let partial = s.app(add_like, v1);
            let (g, z) = (s.var(1), s.var(0));
            let gz = s.app(g, z);
            let c_inner = s.abs(gz);
            let caller = s.abs(c_inner);
            let v2 = leaf(rng, s);
            s.app2(caller, partial, v2)
        }
    }
}
