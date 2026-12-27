// A fixed-width bit-vector as a Church-encoded n-ary tuple of Church Bools, with an
// unrolled ripple-carry `add`, on the unchanged kernel (public API only).

// An item only the tests reach is `#[cfg(test)]`, so both builds are free of dead code and unused imports, and stay so.
#![deny(dead_code, unused_imports)]

use std::time::Instant;
use tatic_kernel::*;
use std::sync::Arc;
use job::{Job, Setup};

pub mod class_laws;
mod classes;
#[cfg(test)]
mod corpus;
mod driver;
#[cfg(test)]
mod encoding_scaling;
pub mod entry;
mod host;
mod held_lt;
mod job;
mod lemma_cache;
mod rewrite;
mod machine;
mod miner;
mod search;
mod streams;
mod task;
mod work;
#[allow(unused_imports)]
use tatic_wasm::encoding::*;
#[allow(unused_imports)]
use rewrite::*;
use host::*;
#[allow(unused_imports)]
use machine::*;
#[allow(unused_imports)]
use search::*;
#[allow(unused_imports)]
use streams::*;

/// The package directory, for tests and regenerators only: an exe reads no file from its build tree, so the data it
/// needs is baked in (`classes::KEY_FILE`, `classes::HELD_FILES`) and a copied exe runs anywhere
/// (`scripts/check/manifest_dir_check.sh`).
#[cfg(test)]
pub(crate) fn crate_dir() -> &'static std::path::Path {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
}

type BitTriple = (Vec<Expr>, Vec<Expr>, Vec<Expr>);
/// Output bits of a circuit from the two operands' bits.
#[cfg(test)]
type BitsDyn = dyn Fn(&[Expr], &[Expr]) -> Vec<Expr>;

// The unit-test exe's allocator, so its timings run on what ships; the binary (`main.rs`) carries its own.
#[cfg(test)]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
