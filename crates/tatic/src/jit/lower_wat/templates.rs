//! The allocator's tests under wasmtime. Its text is `tatic_wasm::print::emit_allocator` (trusted: the gate compares the
//! module's header to it, `gate::header_check`), so the lowering cannot emit another.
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

    /// The allocator alone under wasmtime, with `$hp` and the memory exported so a test can set the pointer and read it back
    /// (the header's text is unchanged: the exports are in this wrapper). `limit_pages` is a store limiter standing in for a
    /// host that refuses a grow.
    struct Rig {
        store: wasmtime::Store<wasmtime::StoreLimits>,
        alloc: wasmtime::TypedFunc<i32, i32>,
        hp: wasmtime::Global,
        memory: wasmtime::Memory,
    }

    impl Rig {
        fn new(limit_pages: Option<usize>) -> Rig {
            let mut w = String::from("(module\n");
            emit_allocator(&mut w);
            w.push_str("  (export \"alloc\" (func $alloc))\n  (export \"hp\" (global $hp))\n  (export \"memory\" (memory 0))\n)\n");
            let engine = wasmtime::Engine::default();
            let module = wasmtime::Module::new(&engine, wat::parse_str(&w).unwrap()).unwrap();
            let mut b = wasmtime::StoreLimitsBuilder::new();
            if let Some(p) = limit_pages {
                b = b.memory_size(p * PAGE_BYTES);
            }
            let mut store = wasmtime::Store::new(&engine, b.build());
            store.limiter(|l| l);
            let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
            Rig {
                alloc: instance.get_typed_func(&mut store, "alloc").unwrap(),
                hp: instance.get_global(&mut store, "hp").unwrap(),
                memory: instance.get_memory(&mut store, "memory").unwrap(),
                store,
            }
        }
        /// `Ok(block)` or `Err(())` for a trap.
        fn call(&mut self, n: u32) -> Result<u32, ()> {
            self.alloc.call(&mut self.store, n as i32).map(|b| b as u32).map_err(|_| ())
        }
        fn hp(&mut self) -> u32 {
            self.hp.get(&mut self.store).unwrap_i32() as u32
        }
        fn set_hp(&mut self, v: u32) {
            self.hp.set(&mut self.store, wasmtime::Val::I32(v as i32)).unwrap();
        }
        fn pages(&self) -> u64 {
            self.memory.size(&self.store)
        }
    }

    /// The declared maximum, in pages and bytes: the allocator's `hp <= memory bytes <= CAP` invariant keeps every sum below
    /// 2^32.
    const CAP_PAGES: u64 = 65535;
    const CAP: u32 = (CAP_PAGES as u32) * (PAGE_BYTES as u32);

    /// A request wholly inside the space left is served without growing; one byte more grows by exactly one page.
    #[test]
    fn alloc_grows_by_exactly_the_pages_a_request_lacks() {
        let mut r = Rig::new(None);
        r.set_hp(65536 - 8);
        assert_eq!(r.call(8), Ok(65536 - 8));
        assert_eq!((r.hp(), r.pages()), (65536, 1), "an exact fit does not grow");
        assert_eq!(r.call(1), Ok(65536));
        assert_eq!((r.hp(), r.pages()), (65537, 2), "one byte more grows one page");
        assert_eq!(r.call(0), Ok(65537));
        assert_eq!((r.hp(), r.pages()), (65537, 2), "a zero request returns hp and changes nothing");
        let mut r = Rig::new(None);
        assert_eq!(r.call(100_000), Ok(0));
        assert_eq!((r.hp(), r.pages()), (100_000, 2));
    }

    /// A grow the host refuses traps and leaves the pointer where it was (it used to be dropped, handing out a block past the
    /// end of memory).
    #[test]
    fn alloc_traps_when_the_grow_is_refused() {
        let mut r = Rig::new(Some(2));
        assert_eq!(r.call(100_000), Ok(0)); // grows to 2 pages, allowed
        assert_eq!((r.hp(), r.pages()), (100_000, 2));
        assert_eq!(r.call(100_000), Err(()), "needs 4 pages, refused");
        assert_eq!((r.hp(), r.pages()), (100_000, 2), "hp unchanged after the trap");
        assert_eq!(r.call(8), Ok(100_000), "and the allocator still serves what fits");
    }

    /// 2^32 - 1 bytes asks for more than the declared maximum from any pointer: a trap, never a wrapped sum.
    #[test]
    fn alloc_of_the_largest_size_traps() {
        let mut r = Rig::new(None);
        assert_eq!(r.call(u32::MAX), Err(()));
        assert_eq!((r.hp(), r.pages()), (0, 1));
    }

    /// The edge of the declared maximum: the memory grown from the host to 65535 pages and the pointer 8 bytes short of its
    /// end. Commits 4 GiB, so ignored: run on any change to `emit_allocator`.
    #[test]
    #[ignore = "commits 4 GiB; run on any change to emit_allocator"]
    fn alloc_at_the_declared_maximum_fits_exactly_then_traps() {
        let mut r = Rig::new(None);
        r.memory.grow(&mut r.store, CAP_PAGES - 1).unwrap();
        assert_eq!(r.pages(), CAP_PAGES);
        r.set_hp(CAP - 8);
        assert_eq!(r.call(8), Ok(CAP - 8));
        assert_eq!(r.hp(), CAP);
        assert_eq!(r.call(1), Err(()), "no byte left: the grow past the maximum is refused");
        assert_eq!(r.hp(), CAP, "hp unchanged after the trap");
        r.set_hp(CAP - 8);
        assert_eq!(r.call(16), Err(()), "16 bytes from 8 short of the end");
        assert_eq!(r.hp(), CAP - 8);
        assert_eq!(r.call(u32::MAX), Err(()));
        assert_eq!(r.call(0), Ok(CAP - 8));
        r.memory.data_mut(&mut r.store)[CAP as usize - 1] = 7; // the last byte is addressable
    }
}
