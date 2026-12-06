//! The gate is the one prover: a compiled term is installed only on `gate::Verdict::Accepted`, the kernel's check of
//! the emitted instruction list itself (`jit.rs#prove_install`). The model provers this module once held (a kernel
//! model of the interpreter's and the compiler's readings, per term shape) are deleted; see `docs/proven.md`.

pub mod gate;

#[cfg(test)]
pub(crate) mod tests;
