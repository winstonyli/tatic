//! Test-only support (compiled under `cfg(test)`).

mod allocator;
pub(crate) mod closure_trace;
pub(crate) mod fuzz_gen;
pub(crate) mod independence;
pub(crate) mod ins_mutate;
pub(crate) mod ir_fuzz;
pub(crate) mod test_corpus;
pub(crate) mod width_reach;

/// The operator of that name, for test code that builds a term by hand.
pub(crate) fn op(name: &str) -> crate::lang::term::PrimOp {
    crate::lang::term::PrimOp::named(name).expect(name)
}
