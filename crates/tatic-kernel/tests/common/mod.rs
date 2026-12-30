//! Shared by the kernel fuzz binaries (`kernel_fuzz.rs`, `kernel_soundness_fuzz.rs`). Cargo builds no test binary from
//! `tests/common/mod.rs`; each fuzz file includes it with `mod common;`.

use tatic_kernel::{self as kernel, Expr};
use tatic_rng::SplitMix64 as Rng;

/// A random `Expr` of at most `depth` levels, its leaves drawn by `leaf(rng, scope)`. `scope` tracks how many binders
/// actually enclose the expression being built (only `Pi`/`Lam`'s own second child sees one more than its parent --
/// matching `tatic-kernel`'s own `shift`/`subst` cutoff convention exactly), so a leaf's "genuinely in scope" `Var` case
/// picks an index that's actually bound somewhere, not just plausible. The draw order is the seed streams' meaning: both
/// fuzz files' seeds name the terms this makes.
pub fn gen_expr(rng: &mut Rng, scope: u32, depth: u32, leaf: &impl Fn(&mut Rng, u32) -> Expr) -> Expr {
    if depth == 0 || rng.below(4) == 0 {
        return leaf(rng, scope);
    }
    let d = depth - 1;
    match rng.below(6) {
        0 => kernel::pi(gen_expr(rng, scope, d, leaf), gen_expr(rng, scope + 1, d, leaf)),
        1 => kernel::lam(gen_expr(rng, scope, d, leaf), gen_expr(rng, scope + 1, d, leaf)),
        2 => kernel::app(gen_expr(rng, scope, d, leaf), gen_expr(rng, scope, d, leaf)),
        3 => kernel::id(gen_expr(rng, scope, d, leaf), gen_expr(rng, scope, d, leaf), gen_expr(rng, scope, d, leaf)),
        4 => kernel::refl(gen_expr(rng, scope, d, leaf)),
        _ => kernel::jelim(
            gen_expr(rng, scope, d, leaf),
            gen_expr(rng, scope, d, leaf),
            gen_expr(rng, scope, d, leaf),
            gen_expr(rng, scope, d, leaf),
            gen_expr(rng, scope, d, leaf),
        ),
    }
}
