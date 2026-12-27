use super::*;
use crate::lang::eval::apply_term;
use crate::support::samples::{
    a_pap_capturing, a_pap_non_capturing, capturing_closure_loop, factorial, gcd, source, twice, twice_inc_5,
};
use crate::testing::test_corpus::{
    calls_a_capturing_closure_picked_by_if, inconsistent_arity_capturing_instance,
    inconsistent_arity_runtime_chosen_instance, inconsistent_arity_saturating_instance,
    inconsistent_arity_under_applying_instance, let_bound_factorial_10,
};

/// The fragment the pipeline compiles for `h`: a partial application has no node of its own, so `try_compile` declines
/// it and `compile_specialised` compiles its expanded (or specialised) form.
fn compile_pipeline(s: &TermStore, h: Hash) -> CompiledFragment {
    let n = crate::jit::shape::peel(s, h).map_or(0, |p| p.0);
    compile_specialised(s, h, n, &crate::verify::spec_check::Laws::default()).expect("the pipeline should compile this term").frag
}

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

/// `if` takes its first arm on any word but 0, and a comparison's answer is the word 0 or 1, usable in arithmetic.
#[test]
fn any_word_is_a_condition_and_a_comparison_is_a_value() {
    const WORDS: [i64; 5] = [0, 1, -1, 1 << 32, i64::MIN];
    let mut s = TermStore::new();
    let pick = source(&mut s, "(lam (x) (if x 10 20))");
    let frag = try_compile(&s, pick).expect("a word is a condition");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();
    for (x, want) in WORDS.into_iter().zip([20, 10, 10, 10, 10]) {
        assert_eq!(func.call(&mut store, x).unwrap(), want, "(if {x} 10 20)");
        assert_eq!(apply_term(&s, pick, &[x]).unwrap(), want, "eval of (if {x} 10 20)");
    }

    let mask = source(&mut s, "(lam (x y) (sub 0 (lt x y)))");
    let frag = try_compile(&s, mask).expect("a comparison is a value");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
    for x in WORDS {
        for y in WORDS {
            let got = func.call(&mut store, (x, y)).unwrap();
            assert_eq!(got, apply_term(&s, mask, &[x, y]).unwrap(), "(sub 0 (lt {x} {y}))");
            assert_eq!(got, if x < y { -1 } else { 0 }, "(sub 0 (lt {x} {y}))");
        }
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
    let term = source(&mut s, "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (let (g (lam (y) (add acc y))) (g n)))))");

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
    let g = source(&mut s, "(lam (z) (let (h (rec f (n) (if (le n 0) z (add n (f (sub n 1)))))) (h 5)))");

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
    // of the calling function's own parameters.
    let mut s = TermStore::new();
    let top = source(&mut s, "((let (cb (lam (z) (add z 1))) (lam (x) (let (y x) (cb y)))) 5)");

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

/// A single, fixed real closure value has exactly one true arity, so
/// a term where the *same* call site pair (`f(1)`/`f(1,2)`) is well-
/// typed no matter which one gets called is structurally impossible
/// (`f(1)` under-applying a real 2-ary `f` gives a `Clo`, never an
/// `Int`). So each runnable test below wraps both calls in an `if`. The
/// saturating, capturing and runtime-chosen instances spell the second arm
/// as the let-bound `f 1` applied to `2` (the same call, curried), chosen
/// by a parameter, so both arms are live and typed and no fold removes
/// either. The under-applying instance keeps a constant false condition
/// (`1 < 0`) over a never-run over-application `f 1 2`, which the
/// specialiser folds away. In every case `f` is called at two arities
/// (both branches are read structurally), so the gate's reading gives its
/// two-binder lambda one parameter and `build` nests every call of it. A
/// closed literal is inlined by `specialise`, which leaves no closure
/// value; a capturing one is not, and compiles as written.
#[test]
fn an_inconsistently_called_parameter_matching_its_own_saturating_arity_agrees_with_the_interpreter() {
    // f's own real arity (2) matches one arm's call (`f 1 2`) exactly; the other arm is the let-bound `f 1` then `2`.
    // The two arities are both live, chosen by the parameter `p`.
    let mut s = TermStore::new();
    let top = inconsistent_arity_saturating_instance(&mut s);

    let c = compile_specialised(&s, top, 1, &crate::verify::spec_check::Laws::default()).expect("compiles specialised");
    let (a_store, a) = crate::verify::spec_check::applied(&s, top, 1).expect("closed");
    assert_eq!(c.term.1, crate::jit::specialise::specialise(&a_store, a, &crate::verify::spec_check::Laws::default()).term, "the closed literal is inlined, not expanded");
    let frag = c.frag;
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<i64, i64>(&mut store, "f").unwrap();
    for p in [1i64, -1] {
        let compiled = func.call(&mut store, p).unwrap();
        assert_eq!(compiled, 3, "p={p}");
        assert_eq!(compiled, apply_term(&s, top, &[p]).unwrap(), "p={p}");
    }
}

#[test]
fn an_inconsistently_called_parameter_matching_its_own_under_applying_arity_agrees_with_the_interpreter() {
    // The *other* shape: f's own real arity (1) matches the taken
    // branch (the `else`, this time -- the condition is always false),
    // and the never-taken `f 1 2` would over-apply f 1's own plain
    // `Int` result, which is never actually evaluated.
    let mut s = TermStore::new();
    let top = inconsistent_arity_under_applying_instance(&mut s);

    let frag = try_compile(&s, top).expect("a module of nested calls compiles as it is");
    let (mut store, instance) = instantiate(&frag.wat());
    let func = instance.get_typed_func::<(), i64>(&mut store, "f").unwrap();
    let compiled = func.call(&mut store, ()).unwrap();
    assert_eq!(compiled, 101);
    assert_eq!(compiled, apply_term(&s, top, &[]).unwrap());
}

#[test]
fn a_capturing_closure_reached_through_an_inconsistently_called_parameter_agrees_with_the_interpreter() {
    // f's own captured value (`k`, from the enclosing scope) has to survive
    // the nested calls. Checked at two different `k` values
    // so a stale/wrong capture offset would show up as a k-independent
    // (wrong) result, not just a rejection.
    let mut s = TermStore::new();
    let top = inconsistent_arity_capturing_instance(&mut s);

    let frag = crate::jit::tests::compiled_nested(&s, top);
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
    // `f`'s own concrete identity here isn't known until runtime at all,
    // chosen by an ordinary `If` between two *different* literal lambdas,
    // the case a call-site-traced "pre-generate every (root,k) wrapper"
    // mechanism could never have covered (see `docs/related-work/` §9).
    let mut s = TermStore::new();
    let top = inconsistent_arity_runtime_chosen_instance(&mut s);

    let frag = crate::jit::tests::compiled_nested(&s, top);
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
    // is a genuine under-application: the reading gives the lambda one
    // parameter (its only call passes one argument), so `try_compile`
    // takes the term as written, creating one closure value that, once
    // called with the remaining argument through the caller's own
    // `call_indirect`, completes the call.
    let mut s = TermStore::new();
    let top = a_pap_non_capturing(&mut s);
    let (_, _, reach) = build(&s, top).expect("builds");
    assert!(reach.nested.iter().flatten().all(|&n| n) && reach.nested.iter().any(|o| !o.is_empty()), "{:?}", reach.nested);
    assert!(try_compile(&s, top).is_some(), "an under-application is a call of a one-parameter closure");

    let frag = compile_pipeline(&s, top);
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
    // itself captures `z`, from the enclosing function's own scope -- the
    // curried closure's environment holds both the already-supplied
    // argument (`3`) and `z`.
    let mut s = TermStore::new();
    let g = a_pap_capturing(&mut s);

    let frag = compile_pipeline(&s, g);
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
fn a_nested_closure_argument_to_a_partial_application_compiles_to_the_interpreters_value() {
    // Regression test for a real bug `tests/compile_fuzz.rs` found when
    // stress-tested well past its own default seed count (250; this
    // reproduces at seed 2117, only reachable at 3,000+): a partially-
    // applied literal lambda whose *supplied* argument itself creates
    // more closures/partial applications. The deleted partial-application
    // wrapper's environment builder once corrupted its own scratch local
    // there. Every partial application now compiles through the reading, and the term
    // stays as the nested-argument regression: its value is -370.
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
        "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (sub acc ((let (v3 (let (v3 (if (eq (mul -13 acc) ((let (v3 (let (v3 acc) (lam (v4) n))) (lam (v4) (v3 v4))) acc)) ((let (v3 (lam (v3) 46)) (lam (v4) (v3 v4))) 24) ((let (v3 -42) (lam (v4) v3)) acc))) (lam (v4) (let (v5 (let (v5 v3) 35)) (if (le 10 acc) n v5))))) (lam (v4) (v3 v4))) -28)))))",
    );

    assert_eq!(
        apply_term(&s, h, &[10, -20]).unwrap(),
        -370,
        "interpreter itself should still agree with this hand-derivation"
    );

    let frag = compile_pipeline(&s, h);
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
    // as by every other part of this module too, not just an oversight
    // in one place. No closure value
    // reaches `f` here, so the call's site is nested (`Reach::nested`) and
    // it is emitted as two nested one-argument calls.
    let mut s = TermStore::new();
    let g = source(&mut s, "(lam (f x) (f x x))");
    let frag = try_compile(&s, g).expect("compiles as a 2-ary call to f");
    assert_eq!(frag.arity, 2);
    assert!(frag.wat().contains("call_indirect $t0 (param i32) (param i64) (result i64)") && !frag.wat().contains("$t1"), "{}", frag.wat());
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
    let f_src = "(lam (a b) (if (lt 0 a) (lam (c) (add (add a b) c)) (lam (c) (add (sub a b) c))))";

    for (a_val, b_val, c_val, expected) in [(10i64, 3i64, 100i64, 113i64), (-5, 3, 100, 92)] {
        let fxyz = source(&mut s, &format!("({f_src} {a_val} {b_val} {c_val})"));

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
    // `(let (fact (rec f (n) ..)) (fact 10))` is the application
    // `((lam (g) (g 10)) (rec f (n) ..))`: a named
    // recursive function passed through the *same* "combinator"
    // machinery a plain lambda value already uses (registered,
    // called via a shared table index), not a special case.
    // Regression test: a closure-arity scan (deleted in the commit
    // `proof: delete the model provers`) used to panic (`unreachable!`)
    // the moment it encountered a bare `Rec` value here -- `Rec` was never
    // actually "handled above" the way its own comment claimed, only `Abs` was.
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
    let c = compile_specialised(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap();
    assert_ne!(c.term.1, h);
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
fn a_checked_specialisation_that_does_not_compile_falls_back_to_the_applied_term() {
    // `f p 3 E`, `f = \a b. if 0 < a then \c. .. else \c. ..`, `E` a non-value over the parameter `p` (so no fold
    // empties it) that is 12287 nodes as a tree and 15 as a DAG. The specialiser distributes `E` into both arms, so the distributed form, and any `Rec` expansion of it, is over
    // MAX_TREE_NODES as a tree while the source is under it: `try_compile` declines the specialised term and the
    // pipeline compiles the applied term `applied(h, 1)`.
    let mut t = String::from("(add p 2)");
    let mut half = String::new();
    for i in 0..11 {
        if i == 10 {
            half = t.clone();
        }
        t = format!("(add {t} {t})");
    }
    let mut s = TermStore::new();
    let h = source(&mut s, &format!("(lam (p) ((let (a p) (lam (b) (if (lt 0 a) (lam (c) (add (add a b) c)) (lam (c) (add (sub a b) c))))) 3 (add {t} {half})))"));
    let (a_store, a) = crate::verify::spec_check::applied(&s, h, 1).expect("closed");
    assert!(tree_size(&a_store, a) <= MAX_TREE_NODES, "the source is within the tree cap");
    let sp = crate::jit::specialise::specialise(&a_store, a, &crate::verify::spec_check::Laws::default());
    assert!(sp.trace.iter().any(|t| t.kind == crate::verify::spec_check::Kind::Dist));
    assert_eq!(crate::verify::spec_check::check(&a_store, a, &sp.trace, sp.term, &crate::verify::spec_check::Laws::default()), Ok(()));
    assert!(tree_size(&sp.store, sp.term) > MAX_TREE_NODES, "h' is within the tree cap; this test needs a larger E");
    assert!(crate::jit::specialise::expand_recs(&sp.store, sp.term).is_none_or(|c| tree_size(&c.store, c.term) > MAX_TREE_NODES));
    assert!(try_compile(&sp.store, sp.term).is_none());
    let c = compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).expect("the applied term compiles");
    assert_eq!(c.term.1, a);
    assert_eq!(c.frag.wat(), try_compile(&a_store, a).unwrap().wat());
}

/// A specialisation whose trace is real but whose claim is not what the
/// trace reaches, so the checker rejects it.
fn a_rejected_candidate() -> (TermStore, Hash, crate::jit::specialise::Specialised) {
    let (s, h) = corpus("partial_application_loop");
    let mut sp = crate::jit::specialise::specialise(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(!sp.trace.is_empty());
    sp.term = source(&mut sp.store, "0"); // a real term in the store, but not what the trace reaches
    (s, h, sp)
}

#[test]
#[cfg_attr(not(debug_assertions), ignore = "the panic is debug-only; see the release twin below")]
#[should_panic(expected = "the specialiser produced a trace the checker rejects")]
fn a_trace_the_checker_rejects_panics_in_debug() {
    let (s, h, sp) = a_rejected_candidate();
    let _ = compile_candidate(s, h, sp, &Laws::default());
}

#[test]
#[cfg(not(debug_assertions))]
fn a_trace_the_checker_rejects_falls_back_to_h_and_is_counted_in_release() {
    let (s, h, sp) = a_rejected_candidate();
    // The counter is process-wide, so compare before and after.
    let before = builder_bugs(BuilderBug::BadTrace);
    let c = compile_candidate(s, h, sp, &Laws::default()).expect("h itself compiles");
    assert_eq!(builder_bugs(BuilderBug::BadTrace), before + 1);
    // `h` is a PAP loop the reading takes as written, so its own compile is `try_compile`'s, not the candidate; the
    // candidate took its store, so the corpus term is rebuilt
    let (s, h2) = corpus("partial_application_loop");
    assert_eq!(h2, h);
    let own = try_compile(&s, h).expect("h compiles");
    assert_eq!(c.term.1, h);
    assert_eq!(c.frag.wat(), own.wat());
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
fn a_rec_whose_body_is_a_rec_expands_to_a_trace_the_checker_takes() {
    // A multi-binder `Rec` used as a value is expanded. Were the `Rec` that is its body expanded too, the expansion's
    // binders would join the outer chain and the outer `Eta` step would meet a `Rec` of four binders under two
    // (`BadTrace`: a panic in a debug build). The pipeline reaches the expansion for each: the reading takes none as written.
    for src in [
        "(lam (x) (rec f1 (v2 v3) (rec f4 (v5 v6) 0)))",
        "(lam (x) (let (r (rec f (a b) (rec g (c d) (add (add a b) (add c d))))) (r x 1 2 3)))",
        "(lam (x) (add 1 ((let (r (rec f (a b) (rec g (c d) (add a c)))) (r x 1)) 2 3)))",
        "(lam (x) (rec f (a b) (rec g (c d) (rec h (e i) (add a (add c e))))))",
    ] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        assert!(try_compile(&s, h).is_none(), "{src}: the expansion is reached only when the term as written declines");
        let c = crate::jit::specialise::expand_recs(&s, h).unwrap_or_else(|| panic!("{src}: expanded"));
        let checked = crate::verify::spec_check::check(&c.store, c.term, &c.trace, h, &crate::verify::spec_check::Laws::default());
        assert!(checked.is_ok(), "{src}: step {}: {}", checked.as_ref().unwrap_err().step, checked.as_ref().unwrap_err().reason);
        // No `builder_bug` on the way (it panics in a debug build).
        let _ = compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default());
    }
}

#[test]
fn an_expanded_term_still_over_the_tree_size_is_declined() {
    // \x. (\f. T) (R2 x), T the 14-fold doubling of `f x`: the argument is a call, never substituted, so the tree stays
    // over the cap; the `Rec` is expanded, and that declines too.
    let mut s = TermStore::new();
    let r = source(&mut s, &crate::testing::test_corpus::expand_shorthand("R2"));
    let mut term = |doublings| {
        let (f, x) = (s.var(0), s.var(1));
        let mut t = s.app(f, x);
        for _ in 0..doublings {
            t = s.prim(crate::testing::op("add"), t, t);
        }
        let fun = s.abs(t);
        let x = s.var(0);
        let pap = s.app(r, x);
        let app = s.app(fun, pap);
        s.abs(app)
    };
    let (small, h) = (term(2), term(14));
    // the control: the same shape under the cap compiles, from its expansion
    assert!(try_compile(&s, small).is_none());
    assert!(compile_specialised(&s, small, 1, &crate::verify::spec_check::Laws::default()).is_some());
    assert!(tree_size(&s, h) > MAX_TREE_NODES);
    assert!(try_compile(&s, h).is_none());
    assert!(crate::jit::specialise::expand_recs(&s, h).is_some());
    // A `BadTrace` would panic here.
    assert!(compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).is_none());
}

#[test]
fn an_oversized_source_compiles_without_consulting_the_checker() {
    // Before the specialiser's early size test, this got a one-step
    // trace the checker rejects, a debug panic here.
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::oversized_source_with_a_shrinking_step(&mut s);
    let n = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
    if let Some(c) = compile_specialised(&s, h, n, &crate::verify::spec_check::Laws::default()) {
        assert_eq!(c.term.1, crate::verify::spec_check::applied(&s, h, n).unwrap().1);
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

/// How many `CallIndirect(t)` through table `t` `code` holds at any depth.
fn call_indirects(code: &[tatic_wasm::machine::Ins], t: usize) -> usize {
    use tatic_wasm::machine::{visit_ins, Ins};
    let mut n = 0;
    visit_ins(code, &mut |i| n += usize::from(*i == Ins::CallIndirect(t)));
    n
}

/// The closure word is rows (an empty environment is `const 0`, extended nowhere) and the call through it is `CallIndirect`, and the
/// table lines the printer shows are the fragment's table list.
#[test]
fn closure_lines_are_rows() {
    use tatic_wasm::machine::Ins;
    let mut s = TermStore::new();
    let h = crate::support::samples::non_tail_closure_carrying_recursion(&mut s);
    let frag = try_compile(&s, h).expect("compiles");
    let records = frag.records();
    let entry = rows(&frag.entry().code);
    for row in [("const", 0), ("shl", 0), ("or", 0)] {
        assert!(entry.contains(&row), "entry lacks {row:?}: {entry:?}");
    }
    let c0 = records[0].expect("$c0 is the recursive function");
    let c0_rows = rows(&c0.code);
    for row in [("shr_u", 0), ("wrap", 0)] {
        assert!(c0_rows.contains(&row), "$c0 lacks {row:?}: {c0_rows:?}");
    }
    assert_eq!(call_indirects(&c0.code, crate::testing::ins_mutate::table_index(&frag, 2)), 1);
    assert!(frag.wat().contains("call_indirect $t0 (param i32) (param i64) (result i64)") && frag.wat().contains("(table $t0 "), "{}", frag.wat());

    let h = twice(&mut s);
    let twice_frag = try_compile(&s, h).expect("compiles");
    assert_eq!(call_indirects(&twice_frag.entry().code, crate::testing::ins_mutate::table_index(&twice_frag, 2)), 2);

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
    let Ins::CallIndirect(t) = block[at] else { unreachable!() };
    let a = frag.tables[t].width;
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
/// one-argument ones; `try_compile` then checks the nested IR against the term (translation validation).
#[test]
fn a_unary_module_nests_every_closure_call_in_the_ir() {
    for src in [
        "(let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (f 1 2))",
        "(let (f (lam (a) (if (lt 0 a) (lam (b) (if (lt 0 b) (lam (c) (add c 1)) (lam (c) c))) (lam (b) (if (lt 0 b) (lam (c) (add c 2)) (lam (c) c)))))) (f 1 2 3))",
        "((let (a 1) (if (lt 0 a) (lam (b) (if (lt 0 b) (lam (c) (add c 1)) (lam (c) c))) (lam (b) (if (lt 0 b) (lam (c) (add c 2)) (lam (c) c))))) 2 3)",
    ] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let (m, ..) = build(&s, h).expect("builds");
        assert_eq!(widest_unknown_call(&m), 1, "{src}: {m:?}");
        assert!(try_compile(&s, h).is_some(), "{src}");
    }
}

/// The head is lowered once, so the nesting costs no `2^k - 1` calls and has no cap: a module of one-argument closures whose variable is
/// called at two arities nests a four-argument call too, and `build` does not decline it (the gate's reading has every
/// call nested). The one-argument call's closure is called on, not added: a closure operand is refused by the reading.
#[test]
fn a_mixed_arity_unary_module_nests_a_four_argument_call() {
    let mut s = TermStore::new();
    // Every lambda's body is an `if`, so none merges with the one inside it into a wider combinator.
    let c = "(lam (c) (if (lt 0 c) (lam (d) d) (lam (d) (add d 1))))";
    let b = format!("(lam (b) (if (lt 0 b) {c} {c}))");
    let h = source(&mut s, &format!("(let (f (lam (a) (if (lt 0 a) {b} {b}))) (add (let (g (f 1)) (g 2 3 4)) (f 1 2 3 4)))"));
    let (m, _, reach) = build(&s, h).expect("builds");
    assert!(reach.nested.iter().flatten().all(|&n| n), "{m:?}");
    assert_eq!(widest_unknown_call(&m), 1, "{m:?}");
}

/// A `Rec` handed bare beside its own eta wrapper is declined: the term as written does not compile, and expanding the
/// bare `Rec` gives the wrapper the base already holds, which `expand_recs` refuses (the checker would contract both).
/// With both bare, or the second `Rec` another one, the term as written does not compile either and its expansion does.
#[test]
fn a_rec_handed_bare_beside_its_own_eta_wrapper_is_declined() {
    let rec = |bound: u32| format!("(rec r (a b) (if (lt 0 a) (if (lt a {bound}) (r (sub a 1) (add b a)) b) (add b x)))");
    let wrapped = format!("(lam (u v) ({} u v))", rec(5));
    let term = |a: &str, b: &str| format!("(lam (x) (let (ap (lam (f) (f x 1))) (add (ap {a}) (ap {b}))))");
    for (a, b, compiles) in [(wrapped.clone(), rec(5), false), (rec(5), rec(5), true), (wrapped, rec(6), true)] {
        let mut s = TermStore::new();
        let h = source(&mut s, &term(&a, &b));
        assert!(try_compile(&s, h).is_none(), "{a} {b}: not read as written");
        assert_eq!(crate::jit::specialise::expand_recs(&s, h).is_some(), compiles, "{a} {b}");
        match compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()) {
            Ok(c) => assert!(compiles && c.term.1 != h, "{a} {b}"),
            Err(d) => assert!(!compiles && matches!(d, Decline::Outside(_)), "{a} {b}: {d:?}"),
        }
    }
}

/// A loop parameter that holds a `Rec` of three binders and a `Rec` of one binder that returns a `Rec` compiles
/// through its expansion: the `Rec` of one binder says one to the parameter (`gate/reach/scan.rs#scan`), so the expanded
/// `Rec` of three is read at one beside it. One of the four h2 templates the lambda-only rule declined.
#[test]
fn a_loop_parameter_holding_recs_of_one_and_three_binders_compiles_expanded() {
    let one = "(rec f (a) (if (le a 0) (rec g (b c) (if (le b 0) c (g (sub b 1) c))) (f (sub a 1))))";
    let three = "(rec f (a b c) (if (le a 0) (add b c) (f (sub a 1) c b)))";
    let mut s = TermStore::new();
    let h = source(&mut s, &format!("(lam (x) ((rec lp (k g) (if (le k 0) (g x 1 2) (lp (sub k 1) {three}))) 2 {one}))"));
    let c = compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()).unwrap_or_else(|d| panic!("declined {d:?}"));
    assert_ne!(c.term.1, h);
    for x in [0i64, 1, 3] {
        let mut jit = crate::jit::JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[x]), apply_term(&s, h, &[x]), "x = {x}");
        assert!(jit.is_kernel_verified(h, 1));
    }
}

/// A generated term that calls a known lambda short of its chain compiles through its expansion: the lambdas the
/// call's result answers are read one argument at a time (`gate/reach/scan.rs#scan_args`). `m1gen-2-274`, one of the
/// six generated terms the reading declined, as written and expanded, until 2026-12-17.
#[test]
fn a_generated_term_calling_a_known_lambda_short_of_its_chain_compiles_expanded() {
    let rows = include_str!("../../../../../docs/runs/2026-12-17/p4-six-terms.tsv");
    let text = rows.lines().find_map(|l| l.strip_prefix("m1gen-2-274\t")).unwrap();
    let mut s = TermStore::new();
    let h = source(&mut s, text.trim());
    let c = compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()).unwrap_or_else(|d| panic!("declined {d:?}"));
    assert_ne!(c.term.1, h);
    for x in [-3i64, 0, 2, 5] {
        let mut jit = crate::jit::JitEngine::new();
        assert_eq!(jit.apply(&s, h, &[x]), apply_term(&s, h, &[x]), "x = {x}");
        assert!(jit.is_kernel_verified(h, 1));
    }
}

/// Of its attempts' declines the pipeline reports the one that got furthest, and of two that got as far the earlier
/// attempt's (`Decline::further`): a cause is never replaced by a later attempt's cause.
#[test]
fn the_furthest_decline_is_reported_and_of_two_as_far_the_earlier() {
    use crate::jit::shape::Why;
    let (a, b) = (Decline::Outside(Why::OwnName), Decline::Outside(Why::Kind));
    assert_eq!(Decline::TooLarge.further(a).further(b), a);
    assert_eq!(a.further(Decline::TableCap).further(b), Decline::TableCap);
    assert_eq!(Decline::Bug.further(a), Decline::Bug);
}

/// An entry whose result is a `Rec` called short is declined at the count it writes (the call returns a closure),
/// and compiled at the count that gives the `Rec` its binders: the applied term of that call (`spec_check::applied`)
/// has the wrapper applied to the call's own variables, which βv contracts.
#[test]
fn an_entry_that_returns_a_rec_called_short_compiles_at_its_calls_count() {
    let rec = "(rec f (a b) (if (le a 0) b (f (sub a 1) (add b a))))";
    for arg in ["x", "3", "(add x 1)"] {
        let mut s = TermStore::new();
        let h = source(&mut s, &format!("(lam (x) ({rec} {arg}))"));
        assert!(try_compile(&s, h).is_none(), "{arg}: not read as written");
        match compile_specialised_why(&s, h, 1, &crate::verify::spec_check::Laws::default()) {
            Err(Decline::Outside(Why::ShortRec)) => {}
            other => panic!("{arg} at 1: {:?}", other.map(|c| c.frag.arity)),
        }
        let c = compile_specialised_why(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap_or_else(|d| panic!("{arg} at 2: {d:?}"));
        assert_eq!(c.frag.arity, 2, "{arg}");
        assert_ne!(c.term.1, h, "{arg}: compiled from the applied term");
    }
}
