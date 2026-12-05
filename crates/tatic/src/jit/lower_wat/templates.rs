//! The allocator's tests under wasmtime. Its text is `tatic_wasm::print::emit_allocator` (trusted: the gate compares the
//! module's header to it, `proof::gate::header_check`), so the lowering cannot emit another.
#[cfg(test)]
mod tests {
    use crate::jit::lower_wat::tests::instantiate;
    use tatic_wasm::print::{emit_allocator, PAGE_BYTES};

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
