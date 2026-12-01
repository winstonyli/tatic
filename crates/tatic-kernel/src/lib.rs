//! A minimal predicative dependent type theory kernel: Pure-Type-System-style
//! Pi + a stratified universe hierarchy, plus Id-types and Sigma-types as
//! the additions beyond a bare PTS.
//!
//! Four primitive term/type formers, total:
//!   - `Sort(i)`: the universe hierarchy `Type_0 : Type_1 : Type_2 ...`
//!   - `Pi`/`Lam`/`App`: dependent function types
//!   - `Id`/`Refl`/`J`: propositional equality, with its eliminator
//!   - `Sigma`/`Pair`/`SigRec`: dependent pairs, with a recursor that
//!     computes on a `Pair` by `refl`
//!
//! There is no primitive inductive type former: base types (Bool, Nat,
//! ...) are postulated (`Postulates`) or Church-encoded (see
//! `tests/church_encoding.rs`), and their eliminators are postulates with
//! explicit computation-rule axioms, not reductions of the kernel. A
//! `W`/`Sup`/`WRec` former once gave inductive types that computed by
//! `refl`, but nothing in the pipeline built one, so it was removed (it
//! survives in git history).
//!
//! Everything else (Bool, Nat, non-dependent pairs, ...) is a *definition*
//! or postulate over these four, not a further primitive. See the tests in `tests/` (`crates/tatic-kernel/src/tests/`)
//! for worked examples, including a proof that uses `J` (symmetry
//! of `Id`) and a `SigRec` projection whose defining equation holds by
//! `refl` alone.
//!
//! Besides those formers a term has `Var` (de Bruijn index), `Free` (a level, for builder parameters) and `Const`
//! (a postulate or definition in `Globals`).
//!
//! This is the trusted core: the proof pipeline (`proof`, `jit`) builds terms and has this module check them; nothing
//! else decides equality or typing. Layout: this file declares the pieces and re-exports them; `expr` holds `Node`/`Expr`
//! and the builders, `stack` the stack growth every traversal shares, `show` the printers, `subst` `shift`/`instantiate`,
//! `hc` the hash-consed memos, `reduce` `whnf`/`def_eq`/`normalize`, and `check` `infer`/`check` with their context and memo.
//! Child modules: `postulates` (builders over `Globals`, not read by the checker) and `tests`.

use hashbrown::HashMap;
use std::fmt;
use spaces::{IdMap, IdSet, Ref, Spaces};

mod spaces;
mod postulates;
mod expr;
mod stack;
mod show;
mod hc;
mod subst;
mod check;
mod reduce;

pub use expr::*;
pub use stack::*;
use show::*;
pub use subst::*;
pub use check::*;
pub use reduce::*;
pub use postulates::*;

pub mod bin;

#[cfg(test)]
mod tests;

// The allocator the lib's tests are timed under (`tatic/src/lib.rs`): the wall-clock ratio tests (`assert_scales` in `tests.rs`, its callers in `tests/`)
// measure against it. The integration tests in the crate's `tests/` directory (outside `src/`) time nothing, so they stay on the system heap.
#[cfg(test)]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
