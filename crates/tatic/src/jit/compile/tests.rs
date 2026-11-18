use super::*;
use crate::lang::eval::apply_term;
use crate::support::samples::{
    a_pap_capturing, a_pap_non_capturing, capturing_closure_loop, factorial, gcd, source, twice, twice_inc_5,
};
use crate::testing::test_corpus::{
    calls_a_capturing_closure_picked_by_if, inconsistent_arity_capturing_instance, inconsistent_arity_parameter,
    inconsistent_arity_runtime_chosen_instance, inconsistent_arity_saturating_instance,
    inconsistent_arity_under_applying_instance, let_bound_factorial_10,
};

fn instantiate(wat: &str) -> (wasmtime::Store<()>, wasmtime::Instance) {
    let bytes = wat::parse_str(wat).expect("valid wat");
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
    (store, instance)
}

#[test]
fn factorial_compiles_and_matches_interpreter() {
    let mut s = TermStore::new();
    let fact = factorial(&mut s);
    let frag = try_compile(&s, fact).expect("should be compilable");
    assert_eq!(frag.arity, 1);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();

    for n in 0..15 {
        let compiled = func.call(&mut store, n).unwrap();
        let interpreted = apply_term(&s, fact, &[n]).unwrap();
        assert_eq!(compiled, interpreted, "mismatch at n={n}");
    }
}

#[test]
fn gcd_two_arg_tail_recursion_compiles() {
    let mut s = TermStore::new();
    let g = gcd(&mut s);
    let frag = try_compile(&s, g).expect("should be compilable");
    assert_eq!(frag.arity, 2);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance
        .get_typed_func::<(i64, i64), i64>(&mut store, "f")
        .unwrap();

    for (a, b) in [(48, 18), (17, 5), (0, 7), (270, 192)] {
        let compiled = func.call(&mut store, (a, b)).unwrap();
        let interpreted = apply_term(&s, g, &[a, b]).unwrap();
        assert_eq!(compiled, interpreted, "mismatch at a={a} b={b}");
    }
}

#[test]
fn twice_alone_compiles_with_a_closure_parameter() {
    // `twice` itself, as a standalone 2-ary function: `f` is a
    // closure parameter (always applied to exactly 1 argument), `x`
    // is a plain Int parameter -- exercises `call_indirect` without
    // going through a combinator table at all (nothing to register:
    // `f`'s VALUE is supplied by the caller, not a literal here).
    let mut s = TermStore::new();
    let t = twice(&mut s);
    let frag = try_compile(&s, t).expect("twice alone should be compilable");
    assert_eq!(frag.arity, 2);
    // Can't call it standalone from Rust (there's no way to pass "a
    // closure index" without a concrete table entry) -- covered
    // end-to-end by `applying_twice_to_a_literal_inc_compiles` below.
    assert!(frag.wat().contains("call_indirect"));
}

#[test]
fn applying_twice_to_a_literal_inc_compiles_and_matches_interpreter() {
    // The higher-order demo term main.rs uses.
    // `twice` and `inc` both become combinators in a shared function
    // table; the whole (closed, zero-arity) expression compiles to a
    // niladic function that calls `twice` directly (statically known)
    // and, inside `twice`, calls `inc` indirectly through the table.
    let mut s = TermStore::new();
    let applied = twice_inc_5(&mut s);

    let frag = try_compile(&s, applied).expect("should be compilable");
    assert_eq!(frag.arity, 0);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    let interpreted = apply_term(&s, applied, &[]).unwrap();
    assert_eq!(compiled, 7);
    assert_eq!(compiled, interpreted);
}

#[test]
fn a_capturing_closure_compiles_and_matches_interpreter() {
    // Both inner lambdas reference `x`, bound by the *outer* function
    // (the picker), not their own parameter range: creating whichever
    // one the `if` picks allocates a fresh, heap-allocated
    // environment capturing `x` (`push_closure_env`); passing the
    // result into the `g` parameter of `\g. g 5` and calling it there
    // exercises the packed env+table-index representation and
    // unpacking it back out at a `call_indirect` site, all in one
    // compiled fragment.
    let mut s = TermStore::new();
    let f = calls_a_capturing_closure_picked_by_if(&mut s);

    let frag = try_compile(&s, f).expect("a capturing closure should compile");
    assert_eq!(frag.arity, 1);
    assert!(frag.wat().contains("call $alloc"), "creating the capturing closure should need the allocator");

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();

    for x in [-7, -1, 0, 1, 3, 100] {
        let compiled = func.call(&mut store, x).unwrap();
        let interpreted = apply_term(&s, f, &[x]).unwrap();
        assert_eq!(compiled, interpreted, "mismatch at x={x}");
    }
}

#[test]
fn self_recursion_creating_a_fresh_capturing_closure_every_iteration_compiles() {
    // A tail loop where *each iteration* creates and immediately
    // calls a fresh closure capturing the current `acc`: exercises
    // the capture staying correctly untouched across the tail loop's own
    // `br $L` (the closure creation/call happens compiling one of the
    // *new* argument values, not the self-call itself) while the
    // closure is called directly, so it is lambda lifted and receives
    // `acc` as a parameter (`lower_wat::direct_only`).
    let mut s = TermStore::new();
    let term = capturing_closure_loop(&mut s);

    let frag = try_compile(&s, term).expect("should compile");
    assert_eq!(frag.arity, 2);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();

    for (n, acc) in [(0, 0), (1, 0), (5, 0), (10, 100)] {
        let compiled = func.call(&mut store, (n, acc)).unwrap();
        let interpreted = apply_term(&s, term, &[n, acc]).unwrap();
        assert_eq!(compiled, interpreted, "mismatch at n={n} acc={acc}");
    }
}

#[test]
fn resetting_hp_between_calls_keeps_memory_bounded_across_many_calls() {
    // Like the test above, but the closure escapes -- it is passed to
    // `\g. g n` rather than called directly -- so its environment is
    // allocated every iteration (a directly called one takes its
    // capture as a parameter; see `lower_wat::direct_only`). This one
    // exercises the actual mechanism `jit.rs` relies on:
    // `needs_hp_reset`/the exported `"hp"` global. Without resetting
    // `hp` to 0 before every call, repeatedly calling the *same* compiled instance -- exactly
    // what `jit.rs`'s cache does -- would leak every capturing
    // closure's environment forever, growing linear memory without
    // bound across the instance's whole lifetime. This confirms both
    // halves: memory genuinely does grow within a single call large
    // enough to cross a page, and resetting `hp` between repeated
    // calls (what `jit.rs`'s `invoke` now does) keeps it bounded no
    // matter how many times the instance is called.
    let mut s = TermStore::new();
    let term = source(&mut s, r"rec f n acc = if n <= 0 then acc else f (n - 1) ((\g. g n) (\y. acc + y))");

    let frag = try_compile(&s, term).expect("should compile");
    assert!(frag.needs_hp_reset, "this term creates escaping capturing closures, so it should need a reset");
    for (n, acc) in [(0, 0), (5, 3)] {
        let (mut store, instance) = instantiate(&frag.wat());
        let func = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
        assert_eq!(func.call(&mut store, (n, acc)).unwrap(), apply_term(&s, term, &[n, acc]).unwrap());
    }

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    let hp = instance.get_global(&mut store, "hp").unwrap();

    // One call large enough to allocate past the first page (10,000
    // closures * 8 bytes each = 80,000 bytes > 65,536).
    func.call(&mut store, (10_000, 0)).unwrap();
    let size_after_one_call = memory.size(&store);
    assert!(size_after_one_call > 1, "a single large call should grow memory past the first page");

    // Reset "hp" (what jit.rs's invoke does before every call) and
    // call again, many times, with the same large n -- memory should
    // NOT keep growing call over call.
    for _ in 0..50 {
        hp.set(&mut store, wasmtime::Val::I32(0)).unwrap();
        func.call(&mut store, (10_000, 0)).unwrap();
    }
    let size_after_many_resetting_calls = memory.size(&store);
    assert_eq!(
        size_after_one_call, size_after_many_resetting_calls,
        "resetting hp between calls should let memory be reused, not keep growing"
    );

    // Without resetting: a further call keeps growing it, showing
    // growth (not the reset) is what caps it above.
    func.call(&mut store, (10_000, 0)).unwrap();
    assert!(
        memory.size(&store) > size_after_many_resetting_calls,
        "without a reset, one more call should grow memory further"
    );
}

#[test]
fn a_self_recursive_combinator_can_also_capture_from_an_enclosing_scope() {
    // The `rec f` is both self-recursive *and* captures `z` from the
    // outer lambda's own scope (two levels out: past its own `n` param
    // and past `Rec`'s own self-binder). Regression test for a real
    // bug found while re-deriving this indexing by hand:
    // `build_read`'s (then `compile_var_read`'s) own capture-resolution
    // formula didn't account for the extra slot `Rec` binds for self,
    // so it disagreed with `free_vars`'s (which does) -- silently
    // reading the *wrong* environment slot whenever a self-recursive
    // combinator captured more than one outward value, or failing to
    // resolve a genuine capture (falling back to the interpreter) with
    // exactly one.
    let mut s = TermStore::new();
    let g = source(&mut s, r"\z. (\h. h 5) (rec f n = if n <= 0 then z else n + f (n - 1))");

    let frag = try_compile(&s, g).expect("a self-recursive capturing combinator should compile");
    assert_eq!(frag.arity, 1);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();

    for z in [-10, 0, 1, 7, 100] {
        let compiled = func.call(&mut store, z).unwrap();
        let interpreted = apply_term(&s, g, &[z]).unwrap();
        assert_eq!(compiled, interpreted, "mismatch at z={z}");
    }
}

#[test]
fn calling_a_closure_reached_through_a_captured_free_variable_compiles() {
    // The nested closure `\y. cb y` calls `cb`, a variable captured
    // from the enclosing scope (not `y`, its own parameter) --
    // exercises the widened call-site support: calling a closure
    // reached through a captured free variable, not just through one
    // of the calling function's own parameters (see
    // `infer_closure_arities`'s docs).
    let mut s = TermStore::new();
    let top = source(&mut s, r"(\cb x. (\y. cb y) x) (\z. z + 1) 5");

    let frag = try_compile(&s, top).expect("calling a closure through a capture should compile");
    assert_eq!(frag.arity, 0);
    assert!(frag.wat().contains("call_indirect"), "cb y should still compile to call_indirect");

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    let interpreted = apply_term(&s, top, &[]).unwrap();
    assert_eq!(compiled, 6);
    assert_eq!(compiled, interpreted);
}

#[test]
fn inconsistent_call_arity_for_a_parameter_now_compiles_via_curried_dispatch() {
    // `f`, a *parameter*, called with
    // inconsistent arities (1 then 2) at different call sites.
    // Unlike a literal lambda (see
    // `partial_application_of_a_literal_lambda_compiles` below),
    // compile.rs has no fixed arity for a parameter to compare
    // against in the first place -- this used to mean rejection
    // outright; it now means every closure-typed-variable call site
    // in this fragment (not just this one -- see `Combinators`'s own
    // docs for why) goes through the curried, one-argument-at-a-time
    // fallback instead. See
    // `an_inconsistently_called_parameter_of_a_bound_closure_still_agrees_with_the_interpreter`
    // below for the fully closed, runnable version of this same
    // shape.
    let mut s = TermStore::new();
    let g = inconsistent_arity_parameter(&mut s);

    let frag = try_compile(&s, g).expect("an inconsistently-called parameter should now compile");
    assert!(frag.wat().contains("call_indirect (type $ty2)"), "should dispatch through the curried fallback:\n{}", frag.wat());
}

#[test]
fn a_combinator_never_reached_as_a_bare_value_gets_no_stage_chain_even_when_the_fragment_needs_generic_dispatch() {
    // `helper` (`\x y. x * y`) is a *distinct* literal from `f_lit`
    // (`\a b. a + b`), so it gets its own combinator index, not
    // `f_lit`'s -- confirmed via `Mul` vs `Add` rather than two
    // structurally identical, and therefore hash-consing-deduplicated,
    // bodies. `f`'s own inconsistent call sites make this whole
    // fragment need generic dispatch (same shape as the acceptance test
    // just above), and `f_lit` genuinely needs a stage chain -- it's
    // passed as `top`'s own argument, a bare value. `helper`, though,
    // is *only* ever called directly and saturated (`helper 3 4`, never
    // passed around, never under-applied) -- it never gets its own index
    // packed into an `i64` anywhere in this fragment, so it should
    // never get a `stage_0` to pack instead. Regression guard for
    // `lower_wat`'s `used_as_bare_value`: reverting the `0..n` filter
    // back to unconditional makes this assertion fail (`helper`'s own
    // `$s{idx}_0`/`$s{idx}_1` show up in the generated WAT even though
    // nothing ever calls through them).
    let mut s = TermStore::new();
    let top = source(&mut s, r"(\f. (if 0 < 1 then f 1 2 else f 1) + (\x y. x * y) 3 4) (\a b. a + b)");

    let frag = try_compile(&s, top).expect("should compile via the curried fallback");
    assert!(frag.wat().contains("call_indirect (type $ty2)"), "f should still dispatch through the curried fallback:\n{}", frag.wat());
    // f_lit's own stage chain must exist (it's genuinely used as a
    // bare value) -- sanity check that the pruning isn't just
    // dropping every stage chain wholesale.
    assert!(frag.wat().contains("(func $s"), "f_lit should still get a stage chain:\n{}", frag.wat());
    // helper is only ever called directly and saturated -- its own
    // combinator index must not have a matching `$s{idx}_` stage
    // chain anywhere in the output. Find helper's own `$c{idx}` block
    // (the one whose body contains `i64.mul`, unlike f_lit's `i64.add`)
    // to learn its index directly, rather than inferring it indirectly.
    let mut helper_idx = None;
    for block in frag.wat().split("  (func $c").skip(1) {
        let idx_str: String = block.chars().take_while(|c| c.is_ascii_digit()).collect();
        let end = block.find("\n  )").unwrap_or(block.len());
        if block[..end].contains("i64.mul") {
            helper_idx = Some(idx_str);
            break;
        }
    }
    let helper_idx = helper_idx.expect("helper's own $c{idx} function should exist in the output");
    assert!(
        !frag.wat().contains(&format!("$s{helper_idx}_")),
        "helper is never used as a bare value and should get no stage chain:\n{}",
        frag.wat()
    );

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    assert_eq!(compiled, apply_term(&s, top, &[]).unwrap());
}

/// A single, fixed real closure value has exactly one true arity, so
/// a term where the *same* call site pair (`f(1)`/`f(1,2)`) is well-
/// typed no matter which one gets called is structurally impossible
/// (confirmed while designing these tests: `f(1)` under-applying a
/// real 2-ary `f` gives a `Clo`, never an `Int`, so summing it with
/// `f(1,2)` the way the acceptance test above does can never itself
/// be well-typed for any single value of `f`). Every runnable test
/// below instead wraps both calls in an `if` whose condition is a
/// *constant* (`0 < 1` or its negation) -- `f` still gets classified
/// `ArityUse::Inconsistent` (the scan walks both branches
/// structurally, unconditionally, regardless of which one a constant
/// condition will actually take at runtime), so the curried fallback
/// still gets exercised in full, but only the one, well-typed branch
/// ever actually *executes* -- exactly the same "only one branch's
/// instructions run" laziness this compiler's `if`/`else` codegen
/// (and the interpreter's own `If` evaluation) already has.
#[test]
fn an_inconsistently_called_parameter_matching_its_own_saturating_arity_agrees_with_the_interpreter() {
    // f's own real arity (2) matches the *taken* branch's own call exactly.
    let mut s = TermStore::new();
    let top = inconsistent_arity_saturating_instance(&mut s);

    let frag = try_compile(&s, top).expect("should compile via the curried fallback");
    assert!(frag.wat().contains("call_indirect (type $ty2)"), "should dispatch through the curried fallback:\n{}", frag.wat());
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    assert_eq!(compiled, 3);
    assert_eq!(compiled, apply_term(&s, top, &[]).unwrap());
}

#[test]
fn an_inconsistently_called_parameter_matching_its_own_under_applying_arity_agrees_with_the_interpreter() {
    // The *other* shape: f's own real arity (1) matches the taken
    // branch (the `else`, this time -- the condition is always false),
    // and the never-taken `f 1 2` would over-apply f 1's own plain
    // `Int` result, which is never actually evaluated.
    let mut s = TermStore::new();
    let top = inconsistent_arity_under_applying_instance(&mut s);

    let frag = try_compile(&s, top).expect("should compile via the curried fallback");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    assert_eq!(compiled, 101);
    assert_eq!(compiled, apply_term(&s, top, &[]).unwrap());
}

#[test]
fn a_capturing_closure_reached_through_an_inconsistently_called_parameter_agrees_with_the_interpreter() {
    // f's own captured value (`k`, from the enclosing scope) has to survive
    // being packed as a `stage_0`-addressed value and read back
    // through a curried dispatch step, not just an ordinary one.
    // Checked at two different `k` values so a stale/wrong capture
    // offset would show up as a k-independent (wrong) result, not
    // just a rejection.
    let mut s = TermStore::new();
    let top = inconsistent_arity_capturing_instance(&mut s);

    let frag = try_compile(&s, top).expect("should compile via the curried fallback");
    assert!(frag.wat().contains("call $alloc"), "creating the capturing closure should need the allocator");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();
    for k_val in [100i64, -7] {
        let compiled = func.call(&mut store, k_val).unwrap();
        assert_eq!(compiled, k_val + 1 + 2, "k={k_val}");
        assert_eq!(compiled, apply_term(&s, top, &[k_val]).unwrap(), "k={k_val}");
    }
}

#[test]
fn a_parameters_own_value_arriving_via_an_if_between_two_literals_still_agrees_once_dispatched_generically() {
    // The sharpest regression guard against silently
    // reverting to a mechanism that only covers a *traced*, single
    // literal root: `f`'s own concrete identity here isn't known
    // until runtime at all, chosen by an ordinary `If` between two
    // *different* literal lambdas, exactly the case a call-site-
    // traced "pre-generate every (root,k) wrapper" mechanism could
    // never have covered (see `docs/related-work/` §9's own discussion of
    // why that narrower alternative was rejected).
    let mut s = TermStore::new();
    let top = inconsistent_arity_runtime_chosen_instance(&mut s);

    let frag = try_compile(&s, top).expect("should compile via the curried fallback");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();

    let compiled_add = func.call(&mut store, 1).unwrap();
    assert_eq!(compiled_add, 3); // add selected: 1+2
    assert_eq!(compiled_add, apply_term(&s, top, &[1]).unwrap());

    let compiled_sub = func.call(&mut store, -1).unwrap();
    assert_eq!(compiled_sub, -1); // sub selected: 1-2
    assert_eq!(compiled_sub, apply_term(&s, top, &[-1]).unwrap());
}

#[test]
fn partial_application_of_a_literal_lambda_compiles() {
    // `(\x y. x + y) 3`, under-applied by one argument, used as a
    // value (an argument to `\g. g 4`, not immediately
    // re-applied at the same App-chain, so `unwind_app_spine` can't
    // collapse it into a single 2-ary call the way curried
    // application normally would -- see
    // `curried_application_is_indistinguishable_from_multi_arg_calls`)
    // is a genuine under-application: exercises the compile-time
    // desugaring into a synthesized wrapper (`register_partial_app`),
    // creating one closure value that, once called with the
    // remaining argument through the caller's own `call_indirect`,
    // completes the call.
    let mut s = TermStore::new();
    let top = a_pap_non_capturing(&mut s);

    let frag = try_compile(&s, top).expect("a partially applied literal lambda should compile");
    assert_eq!(frag.arity, 0);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    let interpreted = apply_term(&s, top, &[]).unwrap();
    assert_eq!(compiled, 7);
    assert_eq!(compiled, interpreted);
}

#[test]
fn partial_application_of_a_capturing_literal_lambda_compiles() {
    // The literal lambda being partially applied (`\x y. x + y + z`)
    // itself captures `z`, from the enclosing function's own scope -- exercises the trickiest
    // part of `Lowering::pap_env`: the wrapper's own environment needs
    // both the already-supplied argument (`3`) *and* a copy of
    // `root`'s own environment (holding `z`), computed at the
    // partial-application site and forwarded to `root`'s own call
    // once the wrapper is completed.
    let mut s = TermStore::new();
    let g = a_pap_capturing(&mut s);

    let frag = try_compile(&s, g).expect("a partially applied capturing lambda should compile");
    assert_eq!(frag.arity, 1);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();

    for z in [-5, 0, 1, 100] {
        let compiled = func.call(&mut store, z).unwrap();
        let interpreted = apply_term(&s, g, &[z]).unwrap();
        assert_eq!(compiled, 7 + z, "mismatch at z={z}");
        assert_eq!(compiled, interpreted, "mismatch at z={z}");
    }
}

#[test]
fn a_pap_wrappers_own_supplied_argument_creating_more_closures_does_not_corrupt_its_environment() {
    // Regression test for a real bug `tests/compile_fuzz.rs` found when
    // stress-tested well past its own default seed count (250; this
    // reproduces at seed 2117, only reachable at 3,000+): a partially-
    // applied literal lambda whose *supplied* argument itself creates
    // more closures/partial applications -- exactly the general shape
    // `partial_application_of_a_capturing_literal_lambda_compiles`
    // above already covers for the *root*'s own captures, but not
    // for an arbitrary supplied-argument expression.
    //
    // `Lowering::pap_env`'s docs explain the mechanism: it (then
    // `push_pap_env`) used to stash the newly-allocated environment's
    // own address in `$envtmp` across the whole loop building it,
    // relying on that local surviving each supplied argument's own
    // lowering -- but a supplied argument is an arbitrary expression,
    // so that can itself recurse into more `push_closure_env`/
    // `pap_env` emission, which reuses `$envtmp` as scratch too,
    // silently corrupting the *outer* wrapper's own remembered
    // address. Fixed by keeping every value the environment needs on
    // the Wasm value stack instead of round-tripping any of it
    // through a local.
    //
    // The term at seed 2117 (a tail-recursive loop whose payload is a
    // closure block under-applying a literal lambda whose own supplied
    // argument is itself another closure block) is kept here,
    // self-contained, as a permanent regression rather than relying on
    // stumbling into this seed again during a future stress run.
    let mut s = TermStore::new();
    // Frozen from tests/compile_fuzz.rs's generator at seed 0x00C0_FFEE_1E55 ^ 2117 (printed with syntax::print;
    // the outer binders renamed from `v0 v1 v2`, which leaves the hash unchanged).
    let h = source(
        &mut s,
        r"rec f n acc = if n <= 0 then acc else f (n - 1) (acc - (\v3. \v4. v3 v4) ((\v3. \v4. (\v5. if 10 <= acc then n else v5) ((\v5. 35) v3)) (if -13 * acc == (\v3. \v4. v3 v4) ((\v3. \v4. n) acc) acc then (\v3. \v4. v3 v4) (\v3. 46) 24 else (\v3. \v4. v3) (-42) acc)) (-28))",
    );

    assert_eq!(
        apply_term(&s, h, &[10, -20]).unwrap(),
        -370,
        "interpreter itself should still agree with this hand-derivation"
    );

    let frag = try_compile(&s, h).expect("this term should still compile");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, (10, -20)).unwrap();
    assert_eq!(compiled, -370, "compiled and interpreted must agree");
}

#[test]
fn curried_application_is_indistinguishable_from_multi_arg_calls() {
    // An honest boundary, not a bug: `\f x. f x x` *looks* like `f`
    // returning a genuine closure (from `f x`) which is then
    // applied to `x` again, but curried application in this term
    // representation has no arity tag at all -- `App(App(f,x),x)` is
    // exactly the same term shape as a plain 2-ary call `f(x,x)`.
    // `unwind_app_spine` can't tell those apart (nothing here could,
    // without adding real arity-annotated types), so this compiles as
    // "call f with 2 args" -- which is what it actually gets treated
    // as by every other part of this module (`infer_closure_arities`
    // included) too, not just an oversight in one place. No closure value
    // reaches `f` here, so the module is unary (`ir::Module::unary`) and the
    // call is emitted as two nested one-argument calls.
    let mut s = TermStore::new();
    let g = source(&mut s, r"\f x. f x x");
    let frag = try_compile(&s, g).expect("compiles as a 2-ary call to f");
    assert_eq!(frag.arity, 2);
    assert!(frag.wat().contains("call_indirect (type $ty2)") && !frag.wat().contains("$ty3"), "{}", frag.wat());
}

#[test]
fn an_over_applied_literal_lambda_returning_a_closure_compiles_and_matches_interpreter() {
    // `f` is the lambda `\a b. ...` in `f_src`; the term applies it to
    // three arguments `x y z`, over-applying it: its own arity is 2
    // (`peel` stops there: its body is an `If`, not a further bare `Abs`, so the two
    // branches don't get folded into `f`'s own combinator the way
    // `\a b c. ..` would), and each branch is itself a fresh, arity-1
    // closure -- already compiled correctly today as an
    // `If`-between-closures *value* (see
    // `a_capturing_closure_compiles_and_matches_interpreter`). What's
    // new is over-applying `f` with a 3rd argument `z`: `f`'s own
    // saturated call (`f(x,y)`) is compiled, then whatever it
    // *returns* is called again through `call_indirect`, exactly like
    // calling a closure-typed variable -- see "Over-application" in
    // `lower_wat.rs`'s module docs on the exact mechanism (evaluating
    // the saturated call twice rather than stashing it in a local
    // across the extra argument's own compilation). Tried at both a
    // positive and a negative `x` so both branches -- and hence both
    // closures registered as separate combinators -- actually get
    // exercised.
    let mut s = TermStore::new();
    let f_src = r"\a b. if 0 < a then (\c. a + b + c) else (\c. a - b + c)";

    for (a_val, b_val, c_val, expected) in [(10i64, 3i64, 100i64, 113i64), (-5, 3, 100, 92)] {
        let fxyz = source(&mut s, &format!(r"({f_src}) ({a_val}) ({b_val}) ({c_val})"));

        let frag = try_compile(&s, fxyz).expect("an over-applied literal lambda returning a closure should compile");
        assert_eq!(frag.arity, 0);
        assert!(frag.wat().contains("call_indirect"));

        let (mut store, instance) = instantiate(&frag.wat());
        let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
        let compiled = func.call(&mut store, ()).unwrap();
        let interpreted = apply_term(&s, fxyz, &[]).unwrap();
        assert_eq!(compiled, expected, "a={a_val} b={b_val} c={c_val}");
        assert_eq!(compiled, interpreted, "a={a_val} b={b_val} c={c_val}");
    }
}

#[test]
fn an_unbound_variable_is_rejected_not_a_panic() {
    // Hand-built: the parser rejects an unbound name.
    // \x. y -- `y` (Var(3), arbitrary) is out of range for this
    // arity-1 function -- regression test for local_index's
    // then_some eagerly underflowing instead of returning None.
    let mut s = TermStore::new();
    let y = s.var(3);
    let f = s.abs(y);
    assert!(try_compile(&s, f).is_none());
}

#[test]
fn a_let_bound_self_recursive_function_compiles_and_matches_interpreter() {
    // `let fact = rec f n = .. in fact 10` desugars to
    // `(\g. g 10) (rec f n = ..)`: a named
    // recursive function passed through the *same* "combinator"
    // machinery a plain lambda value already uses (registered,
    // called via a shared table index), not a special case.
    // Regression test: scan_for_closure_calls used to panic
    // (`unreachable!`) the moment it encountered a bare `Rec` value
    // here -- `Rec` was never actually "handled above" the way its
    // own comment claimed, only `Abs` was.
    let mut s = TermStore::new();
    let applied = let_bound_factorial_10(&mut s);

    let frag = try_compile(&s, applied)
        .expect("a let-bound self-recursive function, called through the table, should compile");
    assert_eq!(frag.arity, 0);

    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    assert_eq!(compiled, 3628800);
    assert_eq!(compiled, apply_term(&s, applied, &[]).unwrap());
}

#[test]
fn build_produces_the_hand_built_ir_for_each_fixture() {
    use crate::jit::ir::fixtures::{factorial, twice, twice_inc};
    for (s, h, want) in [factorial(), twice(), twice_inc()] {
        assert_eq!(build(&s, h).expect("every fixture builds").0, want);
    }
}

fn corpus(name: &str) -> (TermStore, Hash) {
    let (_, s, h) = crate::support::samples::corpus().into_iter().find(|(n, ..)| *n == name).unwrap();
    (s, h)
}

#[test]
fn compile_specialised_compiles_the_checked_specialisation() {
    let (s, h) = corpus("partial_application_loop");
    let c = compile_specialised(&s, h).unwrap();
    assert!(c.specialised.is_some());
    // No closure is left: no table dispatch and no allocator.
    assert!(!c.frag.wat().contains("call_indirect"), "{}", c.frag.wat());
    assert!(!c.frag.wat().contains("$alloc"), "{}", c.frag.wat());
    let (mut store, instance) = instantiate(&c.frag.wat());
    let f = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
    for (n, acc) in [(0, 0), (1, 0), (5, 3), (100, -7)] {
        assert_eq!(f.call(&mut store, (n, acc)).unwrap(), crate::lang::eval::apply_term(&s, h, &[n, acc]).unwrap(), "n={n} acc={acc}");
    }
}

#[test]
fn a_term_with_nothing_to_specialise_compiles_exactly_as_try_compile_does() {
    let (s, h) = corpus("factorial");
    let c = compile_specialised(&s, h).unwrap();
    assert!(c.specialised.is_none());
    assert_eq!(c.frag.wat(), try_compile(&s, h).unwrap().wat());
}

#[test]
fn a_checked_specialisation_that_does_not_compile_falls_back_to_h() {
    // `h` is `f 10 3 100`, `f = \a b. if 0 < a then \c. .. else \c. ..`.
    // Its two βv steps leave `(if 0 < 10 then \c. .. else \c. ..) 100`,
    // an application headed by an `If`, which `build` doesn't cover.
    let (s, h) = corpus("over_application_if_between_closures");
    let sp = crate::jit::specialise::specialise(&s, h);
    assert!(!sp.trace.is_empty());
    assert_eq!(crate::verify::spec_check::check(&s, h, &sp.trace, sp.term), Ok(()));
    assert!(try_compile(&sp.store, sp.term).is_none(), "h' now compiles; this test needs another term");
    let c = compile_specialised(&s, h).expect("h compiles");
    assert!(c.specialised.is_none());
    assert_eq!(c.frag.wat(), try_compile(&s, h).unwrap().wat());
}

/// A specialisation whose trace is real but whose claim is not what the
/// trace reaches, so the checker rejects it.
fn a_rejected_candidate() -> (TermStore, Hash, crate::jit::specialise::Specialised) {
    let (s, h) = corpus("partial_application_loop");
    let mut sp = crate::jit::specialise::specialise(&s, h);
    assert!(!sp.trace.is_empty());
    sp.term = source(&mut sp.store, "0"); // a real term in the store, but not what the trace reaches
    (s, h, sp)
}

#[test]
#[cfg_attr(not(debug_assertions), ignore = "the panic is debug-only; see the release twin below")]
#[should_panic(expected = "the specialiser produced a trace the checker rejects")]
fn a_trace_the_checker_rejects_panics_in_debug() {
    let (s, h, sp) = a_rejected_candidate();
    compile_candidate(&s, h, sp);
}

#[test]
#[cfg(not(debug_assertions))]
fn a_trace_the_checker_rejects_falls_back_to_h_and_is_counted_in_release() {
    let (s, h, sp) = a_rejected_candidate();
    // The counter is process-wide, so compare before and after.
    let before = builder_bugs(BuilderBug::BadTrace);
    let c = compile_candidate(&s, h, sp).expect("h itself compiles");
    assert_eq!(builder_bugs(BuilderBug::BadTrace), before + 1);
    assert!(c.specialised.is_none());
    assert_eq!(c.frag.wat(), try_compile(&s, h).unwrap().wat());
}

#[test]
fn a_term_is_compiled_only_up_to_a_tree_size() {
    // Everything downstream walks the tree, and the emitted code is as
    // big as it, so sharing can't shrink the cost (docs/related-work/ §47).
    let mut s = TermStore::new();
    let at_the_cap = crate::testing::test_corpus::doubling(&mut s, 13);
    assert_eq!(tree_size(&s, at_the_cap), MAX_TREE_NODES);
    assert!(try_compile(&s, at_the_cap).is_some());
    let over = crate::testing::test_corpus::doubling(&mut s, 14);
    assert!(try_compile(&s, over).is_none());
    // Counted without overflow, far past the cap.
    let huge = crate::testing::test_corpus::doubling(&mut s, 200);
    assert_eq!(tree_size(&s, huge), MAX_TREE_NODES + 1);
}

#[test]
fn a_curried_term_still_over_the_tree_size_is_declined() {
    // \x. (\f. T) (\a b. a + b + x), T the 14-fold doubling of `f x x`: the capturing argument is used too often to be
    // substituted, so the tree stays over the cap; the curry rewrites it, and the second attempt declines too.
    let mut s = TermStore::new();
    let (f, x) = (s.var(0), s.var(1));
    let mut t = s.app2(f, x, x);
    for _ in 0..14 {
        t = s.prim(crate::lang::term::PrimOp::Add, t, t);
    }
    let fun = s.abs(t);
    let (a, b, xx) = (s.var(1), s.var(0), s.var(2));
    let ab = s.prim(crate::lang::term::PrimOp::Add, a, b);
    let body = s.prim(crate::lang::term::PrimOp::Add, ab, xx);
    let inner = s.abs(body);
    let lam = s.abs(inner);
    let app = s.app(fun, lam);
    let h = s.abs(app);
    assert!(tree_size(&s, h) > MAX_TREE_NODES);
    assert!(try_compile(&s, h).is_none());
    assert!(crate::jit::specialise::curry(&s, h).is_some());
    // A `BadTrace` would panic here.
    assert!(compile_specialised(&s, h).is_none());
}

#[test]
fn an_oversized_source_compiles_without_consulting_the_checker() {
    // Before the specialiser's early size test, this got a one-step
    // trace the checker rejects, a debug panic here.
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::oversized_source_with_a_shrinking_step(&mut s);
    if let Some(c) = compile_specialised(&s, h) {
        assert!(c.specialised.is_none());
    }
}

/// No `Ins` at any depth of `code` is `Raw`.
fn no_raw(code: &[tatic_wasm::machine::Ins]) -> bool {
    use tatic_wasm::machine::Ins;
    code.iter().all(|i| match i {
        Ins::Raw(_) => false,
        Ins::If(t, e) => no_raw(t) && no_raw(e),
        _ => true,
    })
}

/// The straight-line gate's fragment (v0.7): each of these entry bodies is
/// the machine models in full, with no `Raw` line.
#[test]
fn fragment_bodies_contain_no_raw() {
    let mut s = TermStore::new();
    let mut frags = vec![];
    for build in [crate::support::samples::inc, crate::support::samples::straight_line] {
        let h = build(&mut s);
        frags.push(try_compile(&s, h).unwrap());
    }
    let h = crate::testing::test_corpus::doubling(&mut s, 4);
    frags.push(try_compile(&s, h).unwrap());
    for build in [crate::support::samples::a_capturing_closure_call, a_pap_capturing] {
        let h = build(&mut s);
        let c = compile_specialised(&s, h).unwrap();
        assert!(c.specialised.is_some());
        frags.push(c.frag);
    }
    for frag in &frags {
        assert!(no_raw(&frag.entry().code), "{:?}", frag.entry());
    }
}

/// Every row of `code` at any depth, as `(name, operand)`.
fn rows(code: &[tatic_wasm::machine::Ins]) -> Vec<(&'static str, i64)> {
    use tatic_wasm::machine::{visit_ins, Ins};
    let mut out = vec![];
    visit_ins(code, &mut |i| {
        if let Ins::Row { name, operand } = i {
            out.push((*name, *operand));
        }
    });
    out
}

/// How many `CallIndirect(a)` with this `a` `code` holds at any depth.
fn call_indirects(code: &[tatic_wasm::machine::Ins], a: usize) -> usize {
    use tatic_wasm::machine::{visit_ins, Ins};
    let mut n = 0;
    visit_ins(code, &mut |i| n += usize::from(*i == Ins::CallIndirect(a)));
    n
}

/// The closure word is rows (an empty environment is `const 0`, extended nowhere) and the call through it is `CallIndirect`: no record of these fragments holds a `Raw`, and the
/// `$ty{w}` lines the printer shows are derived from the `CallIndirect` widths.
#[test]
fn closure_lines_are_rows() {
    use tatic_wasm::machine::Ins;
    let mut s = TermStore::new();
    let h = crate::support::samples::non_tail_closure_carrying_recursion(&mut s);
    let frag = try_compile(&s, h).expect("compiles");
    assert!(!frag.curried);
    let records = frag.records();
    for r in records.iter().flatten() {
        assert!(no_raw(&r.code), "{r:?}");
    }
    let entry = rows(&frag.entry().code);
    for row in [("const", 0), ("shl", 0), ("or", 0)] {
        assert!(entry.contains(&row), "entry lacks {row:?}: {entry:?}");
    }
    let c0 = records[0].expect("$c0 is the recursive function");
    let c0_rows = rows(&c0.code);
    for row in [("shr_u", 0), ("wrap", 0)] {
        assert!(c0_rows.contains(&row), "$c0 lacks {row:?}: {c0_rows:?}");
    }
    assert_eq!(call_indirects(&c0.code, 2), 1);
    assert!(frag.wat().contains("call_indirect (type $ty2)") && frag.wat().contains("(type $ty2 (func (param i32) (param i64) (result i64)))"));

    let h = twice(&mut s);
    let twice_frag = try_compile(&s, h).expect("compiles");
    assert_eq!(call_indirects(&twice_frag.entry().code, 2), 2);

    // the arguments of a `CallIndirect` are found whole, a nested `call` among them: the head (the over-application's
    // saturated call) is lowered once, ahead of the env half, and read back at the last argument position
    let h = crate::support::samples::tail_recursive_loop_with_if_between_closures_self_call_arg(&mut s);
    let frag = try_compile(&s, h).expect("compiles");
    let arities = crate::testing::ins_mutate::arities(&frag);
    fn find(block: &[Ins]) -> Option<(&[Ins], usize)> {
        for (i, ins) in block.iter().enumerate() {
            match ins {
                Ins::CallIndirect(_) => return Some((block, i)),
                Ins::If(t, e) => {
                    if let Some(f) = find(t).or_else(|| find(e)) {
                        return Some(f);
                    }
                }
                _ => {}
            }
        }
        None
    }
    let (block, at) = frag.records().iter().flatten().find_map(|r| find(&r.code)).expect("a CallIndirect");
    let Ins::CallIndirect(a) = block[at] else { unreachable!() };
    let ranges = crate::testing::ins_mutate::arg_ranges(&block[..at], a + 1, &arities, tatic_wasm::wasm::table());
    assert_eq!(ranges.len(), a + 1);
    let (first, last) = (&ranges[0], ranges.last().unwrap());
    assert!(block[first.clone()].iter().any(|i| matches!(i, Ins::Call(_))), "{:?}", &block[first.clone()]);
    assert!(matches!(block[last.clone()], [Ins::Row { name: "local.get", .. }, Ins::Row { name: "wrap", .. }]), "{:?}", &block[last.clone()]);
    assert_eq!((ranges[0].start, last.end), (0, at));
}

/// The widest closure call in `m`'s functions.
fn widest_unknown_call(m: &ir::Module) -> usize {
    fn go(n: &ir::Node) -> usize {
        let own = if let ir::Node::CallUnknown { args, .. } = n { args.len() } else { 0 };
        n.children().into_iter().map(go).fold(own, usize::max)
    }
    m.funcs().map(|f| go(&f.body)).max().unwrap_or(0)
}

/// Every closure value is arity 1, so `build` nests the 2- and 3-argument calls (an over-application among them) into
/// one-argument ones and keeps `Fast`; `try_compile` then checks the nested IR against the term (translation validation).
#[test]
fn a_unary_module_nests_every_closure_call_in_the_ir() {
    for src in [
        r"(\f. f 1 2) (\a. if 0 < a then (\b. b + 1) else (\b. b - 1))",
        r"(\f. f 1 2 3) (\a. if 0 < a then (\b. if 0 < b then (\c. c + 1) else (\c. c)) else (\b. if 0 < b then (\c. c + 2) else (\c. c)))",
        r"(\a. if 0 < a then (\b. if 0 < b then (\c. c + 1) else (\c. c)) else (\b. if 0 < b then (\c. c + 2) else (\c. c))) 1 2 3",
    ] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let (m, _) = build(&s, h).expect("builds");
        assert_eq!((m.dispatch, widest_unknown_call(&m)), (ir::Dispatch::Fast, 1), "{src}: {m:?}");
        assert!(try_compile(&s, h).is_some(), "{src}");
    }
}

/// The head is lowered once, so the nesting costs no `2^k - 1` calls and has no cap: a unary module whose variable is
/// called at two arities (`needs_generic_dispatch`) nests a four-argument call too, and stays `Fast` rather than going
/// `Curried`.
#[test]
fn a_generic_unary_module_nests_a_four_argument_call_and_stays_fast() {
    let mut s = TermStore::new();
    // Every lambda's body is an `if`, so none merges with the one inside it into a wider combinator.
    let c = r"(\c. if 0 < c then (\d. d) else (\d. d + 1))";
    let b = format!(r"(\b. if 0 < b then {c} else {c})");
    let h = source(&mut s, &format!(r"(\f. f 1 + f 1 2 3 4) (\a. if 0 < a then {b} else {b})"));
    let (m, _) = build(&s, h).expect("builds");
    assert!(m.unary(), "{m:?}");
    assert_eq!((m.dispatch, widest_unknown_call(&m)), (ir::Dispatch::Fast, 1), "{m:?}");
}
