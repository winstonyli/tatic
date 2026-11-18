//! The module-level templates of the lowering: the bump allocator and the
//! partial-application wrapper. Each is fixed text with no IR body, so it
//! stays text when function bodies become `Ins` lists (`lower_wat.rs` emits the bodies).
use super::*;

/// Emits a bump allocator: one page (64KiB) of linear memory, a mutable
/// global `$hp` tracking the next free byte, and an `$alloc` function that
/// hands out `$n` bytes at a time, growing the memory (via `memory.grow`)
/// whenever `$hp` would run past the end of what's currently allocated.
/// Never reclaimed -- compiled instances are short-lived and per-call (see
/// `jit.rs`), so there's no GC here, just like there's no GC in the
/// combinator table above. `lower` emits this only when something
/// allocates: a combinator with a non-empty environment
/// (`push_closure_env`) or a partial-application wrapper (`Lowering::pap_env`);
/// a compiled fragment with neither gets no memory section.
pub(in crate::jit) fn emit_allocator(w: &mut String) {
    w.push_str("  (memory 1)\n");
    w.push_str("  (global $hp (mut i32) (i32.const 0))\n");
    w.push_str("  (func $alloc (param $n i32) (result i32)\n");
    w.push_str("    (local $base i32)\n");
    w.push_str("    (local $need i32)\n");
    push_line(w, 4, "global.get $hp");
    push_line(w, 4, "local.set $base");
    push_line(w, 4, "local.get $base");
    push_line(w, 4, "local.get $n");
    push_line(w, 4, "i32.add");
    push_line(w, 4, "local.set $need");
    // Grow if $need would exceed the current memory size in bytes.
    push_line(w, 4, "local.get $need");
    push_line(w, 4, "memory.size");
    push_line(w, 4, &format!("i32.const {PAGE_BYTES}"));
    push_line(w, 4, "i32.mul");
    push_line(w, 4, "i32.gt_u");
    push_line(w, 4, "if");
    // pages_needed = ceil(($need - current_bytes) / PAGE_BYTES)
    push_line(w, 6, "local.get $need");
    push_line(w, 6, "memory.size");
    push_line(w, 6, &format!("i32.const {PAGE_BYTES}"));
    push_line(w, 6, "i32.mul");
    push_line(w, 6, "i32.sub");
    push_line(w, 6, "i32.const 65535");
    push_line(w, 6, "i32.add");
    push_line(w, 6, &format!("i32.const {PAGE_BYTES}"));
    push_line(w, 6, "i32.div_u");
    push_line(w, 6, "memory.grow");
    push_line(w, 6, "drop");
    push_line(w, 4, "end");
    push_line(w, 4, "local.get $need");
    push_line(w, 4, "global.set $hp");
    push_line(w, 4, "local.get $base");
    w.push_str("  )\n");
}

/// Emits a synthesized partial-application wrapper (`name` = `$c{idx}`,
/// its assigned table index) -- `root` (a literal combinator, already
/// registered at `root_idx` with its own arity `root_arity`) was applied
/// to only `supplied` of its arguments (an `ir::Combinator::Pap`, built
/// from an under-application); this wrapper takes the remaining
/// `root_arity - supplied` arguments and completes the call. Its own
/// environment layout is fixed by `(root_idx, supplied)` alone -- slot `0`
/// is `root`'s own environment pointer (as an `i64`, zero-extended, for
/// slot uniformity with every other slot), slots `1..=supplied` are the
/// values of the arguments `root` was already applied to -- see
/// `Lowering::pap_env`, which builds exactly this layout at each creation
/// site. Entirely self-contained (no IR body, unlike an ordinary
/// combinator's): every value here is just a fixed offset into
/// the environment pointer (local `0`), or one of this function's own
/// parameters (local `i + 1`), forwarded straight into a single,
/// statically-known `call`. Printed like every other body: numeric locals
/// and an unnamed header (t1).
pub(super) fn emit_pap_wrapper(name: &str, root_idx: usize, root_arity: usize, supplied: usize, w: &mut String) {
    let remaining = root_arity - supplied;
    w.push_str(&format!("  (func ${name} (param i32)"));
    for _ in 0..remaining {
        w.push_str(" (param i64)");
    }
    w.push_str(" (result i64)\n");
    push_line(w, 4, "local.get 0");
    push_line(w, 4, "i64.load offset=0");
    push_line(w, 4, "i32.wrap_i64");
    for slot in 0..supplied {
        push_line(w, 4, "local.get 0");
        push_line(w, 4, &format!("i64.load offset={}", (slot + 1) * WORD_BYTES));
    }
    for i in 0..remaining {
        push_line(w, 4, &format!("local.get {}", i + 1));
    }
    push_line(w, 4, &format!("call $c{root_idx}"));
    w.push_str("  )\n");
}

fn push_line(w: &mut String, indent: usize, s: &str) {
    for _ in 0..indent {
        w.push(' ');
    }
    w.push_str(s);
    w.push('\n');
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jit::lower_wat::tests::instantiate;

    /// Wraps `emit_allocator`'s output in a minimal module that exports
    /// `$alloc` directly, so the tests below can call it from Rust without
    /// needing any of the rest of `try_compile`'s machinery.
    fn instantiate_allocator() -> (wasmtime::Store<()>, wasmtime::Instance) {
        let mut w = String::new();
        w.push_str("(module\n");
        emit_allocator(&mut w);
        w.push_str("  (export \"alloc\" (func $alloc))\n");
        w.push_str("  (export \"memory\" (memory 0))\n");
        w.push_str(")\n");
        instantiate(&w)
    }

    #[test]
    fn alloc_bumps_the_pointer_by_the_requested_size_each_call() {
        let (mut store, instance) = instantiate_allocator();
        let alloc = instance.get_typed_func::<i32, i32>(&mut store, "alloc").unwrap();

        let a = alloc.call(&mut store, 8).unwrap();
        let b = alloc.call(&mut store, 16).unwrap();
        let c = alloc.call(&mut store, 4).unwrap();
        assert_eq!(a, 0);
        assert_eq!(b, 8);
        assert_eq!(c, 24);
    }

    #[test]
    fn alloc_grows_memory_once_the_initial_page_is_exhausted() {
        let (mut store, instance) = instantiate_allocator();
        let alloc = instance.get_typed_func::<i32, i32>(&mut store, "alloc").unwrap();
        let memory = instance.get_memory(&mut store, "memory").unwrap();

        assert_eq!(memory.size(&store), 1); // one 64KiB page to start

        // Exhaust the first page, forcing at least one `memory.grow`.
        let first = alloc.call(&mut store, 60_000).unwrap();
        let second = alloc.call(&mut store, 60_000).unwrap();
        assert_eq!(first, 0);
        assert_eq!(second, 60_000);
        assert!(memory.size(&store) > 1, "should have grown past the first page");

        // The allocation is actually usable: write through both pointers
        // and read the bytes back, including past the old page boundary.
        memory.data_mut(&mut store)[first as usize] = 0xAB;
        memory.data_mut(&mut store)[second as usize + 59_999] = 0xCD;
        assert_eq!(memory.data(&store)[first as usize], 0xAB);
        assert_eq!(memory.data(&store)[second as usize + 59_999], 0xCD);
    }

    /// A refused `memory.grow` (here a 2-page cap, standing in for the 4 GiB
    /// edge) is dropped by the allocator, so `alloc` still returns a pointer,
    /// but its block lies past the end of memory: a later access traps
    /// instead of reading a wrong value. (Does not exercise the `i32` wrap
    /// itself, which needs 4 GiB.)
    #[test]
    fn alloc_past_a_refused_grow_hands_out_an_out_of_bounds_block() {
        let mut w = String::new();
        w.push_str("(module\n");
        emit_allocator(&mut w);
        w.push_str("  (export \"alloc\" (func $alloc))\n");
        w.push_str("  (export \"memory\" (memory 0))\n");
        w.push_str(")\n");
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, wat::parse_str(&w).unwrap()).unwrap();
        let limits = wasmtime::StoreLimitsBuilder::new().memory_size(2 * PAGE_BYTES).build();
        let mut store = wasmtime::Store::new(&engine, limits);
        store.limiter(|l| l);
        let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
        let alloc = instance.get_typed_func::<i32, i32>(&mut store, "alloc").unwrap();
        let memory = instance.get_memory(&mut store, "memory").unwrap();

        let ok = alloc.call(&mut store, 100_000).unwrap(); // grows to 2 pages, allowed
        assert!(ok as usize + 100_000 <= memory.data_size(&store));
        let bad = alloc.call(&mut store, 100_000).unwrap(); // needs 4 pages, refused
        assert_eq!(memory.size(&store), 2);
        assert!(bad as usize + 100_000 > memory.data_size(&store), "block must lie out of bounds");
    }
}
