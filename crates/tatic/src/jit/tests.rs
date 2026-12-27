
#[test]
fn the_verify_battery_probes_zero_negatives_and_a_loop_that_runs_many_times() {
    // Outside the gate's fragment, `verify` is the only check that runs the
    // emitted code, and that depends on the battery reaching these; the cap
    // at 12 (docs/related-work/ §71) must not shrink it below them.
    let samples: Vec<i64> = sample_arg_vectors(1).into_iter().map(|v| v[0]).collect();
    assert!(samples.contains(&0), "no zero");
    assert!(samples.iter().any(|&a| a < 0), "no negative");
    assert!(samples.iter().any(|&a| a >= 10), "no input that iterates 10+ times");
}
use super::*;
use crate::support::samples::{
    a_pap_capturing, a_pap_non_capturing, capturing_closure_loop, closure_typed_loop_carried_parameter_loop,
    factorial, fib, gcd, inc, inconsistent_arity_loop_carried_parameter_loop, source, twice_inc_5,
};
use crate::testing::test_corpus::{
    a_pap_of_a_capturing_self_recursive_combinator, a_pap_of_a_self_recursive_combinator,
    inconsistent_arity_capturing_instance, inconsistent_arity_iterate, inconsistent_arity_runtime_chosen_instance,
    inconsistent_arity_saturating_instance, inconsistent_arity_under_applying_instance,
    iterate_creating_a_closure_over_g, let_bound_factorial_10, over_application_if_between_closures_of_params,
};
use crate::lang::term::TermStore;

#[test]
fn a_closure_of_the_wrong_arity_off_the_samples_installs_nested() {
    let mut s = TermStore::new();
    let h = source(
        &mut s,
        "(lam (n) (let (g (lam (x y) (add (add x y) n))) (if (eq n 777) (add (let (k (g 1)) (k n)) (let (k (g 2)) (k n))) n)))",
    );
    // Well typed, but `g` is called with one argument everywhere and
    // bound to a two-argument closure, so the fragment dispatches at the
    // wrong arity: it traps at n = 777, which no sample reaches. Types
    // don't see arity, so typing.rs accepts it. What makes it sound is the
    // gate's closure reading (`gate::reach::closures`, run first by `build`):
    // `g` is only ever called with one argument, so its lambda is read one
    // parameter at a time and every call is nested; the code no longer traps
    // at 777 (this pin used to assert the trap, then a compile from the `Rec` expansion).
    assert!(crate::verify::typing::well_typed(&s, h, 1).is_some());
    let frag = compiled_nested(&s, h);
    let raw = JitEngine::new();
    assert_eq!(raw.instantiate(&frag.wat()).unwrap().invoke(&[777], raw.room(), &mut 0), eval::apply_term(&s, h, &[777]));
    let mut jit = JitEngine::new();
    for n in [0, 1, 776, 777, 778] {
        assert_eq!(jit.apply(&s, h, &[n]), eval::apply_term(&s, h, &[n]), "n={n}");
    }
    assert_eq!((jit.stats.compiled, jit.stats.declined_no_universal_proof), (1, 0), "{:?}", jit.stats);
}

#[test]
fn an_ill_typed_branch_off_the_samples_is_not_miscompiled() {
    // `g 1 + g` adds a closure to an Int: `eval` fails with TypeError
    // at n = 777, which no sample hits.
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (n) (let (g (lam (x) (add x n))) (if (eq n 777) (add (g 1) g) n)))");
    // The closure is an operand of `add`: the reading's number marks refuse the term (`reach.rs#kinds_agree`), so no
    // fragment is built and the typing gate, which would refuse it too, is never asked.
    assert!(crate::verify::typing::well_typed(&s, h, 1).is_none());
    assert!(crate::gate::reach::closures(&s, h).is_err());
    assert!(crate::jit::compile::compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).is_none());
    let mut jit = JitEngine::new();
    for n in [0, 1, 776, 777, 778] {
        assert_eq!(jit.apply(&s, h, &[n]), eval::apply_term(&s, h, &[n]), "n={n}");
    }
    assert_eq!((jit.stats.compiled, jit.stats.declined_ill_typed, jit.stats.interpreted), (0, 0, 5));
}

#[test]
fn a_closure_argument_of_the_wrong_arity_installs_the_specialisation() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (n) ((let (g (lam (x y) (add x y))) (g 1)) n))");
    // `\g. g 1` gives `g : Clo_1`, but the argument is a `Clo_2`. The
    // JIT installs the specialisation `\n. 1 + n` instead.
    let c = crate::jit::compile::compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).expect("the call compiles");
    assert_eq!(c.term.1, source(&mut TermStore::new(), "(lam (n) (add 1 n))"));
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[4]), Ok(5));
    assert_eq!(jit.stats.compiled, 1);
}

#[test]
fn an_open_redex_is_not_contracted_away_by_the_jit() {
    // Final review's probe: before the checker required a closed
    // source, `(\x. 0) v5` was contracted to `0`, `h'` compiled, no
    // sample hit 777, the universal proof on `h'` installed it, and
    // the JIT returned Ok(0) where `eval` fails. Whatever the JIT does
    // with this term, it must agree with `eval`.
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::open_redex_probe(&mut s);
    let mut jit = JitEngine::new();
    for n in [0, 1, 776, 777, 778, -777] {
        assert_eq!(jit.apply(&s, h, &[n]), eval::apply_term(&s, h, &[n]), "n={n}");
    }
    assert_eq!(eval::apply_term(&s, h, &[777]), Err(EvalError::UnboundVariable));
}

#[test]
fn the_installation_proof_is_about_the_specialised_term() {
    // The gate has no reading of `(\g. (\k. k) g) (\x. x + 1) n` itself (`g`
    // is passed to a call), but its specialisation `n + 1` is plain
    // arithmetic. So installing it at all depends on proving `h'`, not `h`.
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, "(lam (n) ((let (g (lam (x) (add x 1))) (let (k g) k)) n))").unwrap();
    let sp = crate::jit::specialise::specialise(&s, h, &crate::verify::spec_check::Laws::default());
    let mut jit = JitEngine::new();
    // `n + 1` is a fragment term: the gate proves its emitted body
    let c = crate::jit::compile::compile_specialised(&sp.store, sp.term, 1, &crate::verify::spec_check::Laws::default()).expect("n + 1 compiles");
    assert!(JitEngine::prove_install(&c.term.0, c.term.1, &c.frag, crate::verify::typing::well_typed(&c.term.0, c.term.1, c.frag.arity).unwrap()).is_ok());
    for n in [0, 5, -7] {
        assert_eq!(jit.apply(&s, h, &[n]), Ok(n + 1));
    }
    assert_eq!((jit.stats.compiled, jit.stats.declined_no_universal_proof), (1, 0));
}

#[test]
fn sample_arg_vectors_for_arity_zero_is_a_single_trivial_sample() {
    // `vec![a; 0]` is `[]` regardless of `a` -- without the dedicated
    // `0` arm, the `_` catch-all would push the same empty sample
    // once per `SAMPLE_ARGS[..6]` entry (see `sample_arg_vectors`'s
    // own comment and `docs/related-work/` §9 for the redundant-proof-
    // search cost this was causing).
    assert_eq!(sample_arg_vectors(0), vec![Vec::<i64>::new()]);
}

#[test]
fn sample_arg_vectors_for_higher_arity_includes_a_genuinely_distinct_sample() {
    // Before this fix, the `_` (arity >= 3) arm only ever generated
    // `vec![a; arity]` -- every position the *same* value -- despite
    // its own comment claiming an "all-small-distinct" diagonal too.
    // A compiled-code bug that swaps or misindexes two argument
    // positions is structurally invisible to an all-equal sample
    // (swapping equal values changes nothing), so `verify()` would
    // have missed
    // exactly that bug class for every arity->=3 term. Confirm at
    // least one generated sample now has genuinely different values
    // at different positions, for a couple of arities.
    for arity in [3, 4, 5] {
        let samples = sample_arg_vectors(arity);
        assert!(
            samples.iter().any(|s| s.iter().collect::<hashbrown::HashSet<_>>().len() > 1),
            "arity {arity}: no sample has distinct argument values: {samples:?}"
        );
    }
}

#[test]
fn invoke_agrees_with_the_interpreter_past_the_stack_buffer_threshold() {
    // `invoke`'s own `STACK_ARGS` bound (8) is meant to be transparent:
    // a call with more arguments than that must still agree with the
    // interpreter via the heap-`Vec` fallback, not just avoid crashing.
    // A 10-ary sum is the simplest term whose arity exceeds the bound.
    let mut s = TermStore::new();
    let top = source(&mut s, "(lam (a b c d e f g h i j) (add (add (add (add (add (add (add (add (add j i) h) g) f) e) d) c) b) a))");
    let args: Vec<i64> = (1..=10).collect();

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &args).unwrap(), eval::apply_term(&s, top, &args).unwrap());
    // Without this, a broken `invoke` wouldn't necessarily show up as a
    // wrong *value* here: `verify()` itself calls `invoke` on its own
    // sample battery, so a corrupted heap-fallback call would just make
    // verification disagree and safely blacklist the term to the
    // interpreter (confirmed directly: a deliberately truncated
    // heap-fallback buffer made this assertion fail with compiled=0,
    // not a wrong sum) -- this assertion is what actually forces the
    // comparison above through the compiled path.
    assert_eq!(jit.stats.compiled, 1, "must actually exercise the compiled path, not silently fall back to the interpreter");
}

#[test]
fn a_call_at_another_count_is_declined_at_that_count_only() {
    // `eval::apply_term` is fully generic over arg count: `factorial` (a `Rec` of one binder) called with 0 args
    // answers an unapplied closure and fails with a clean `TypeError`. The cache is keyed by the term and the call's
    // count, so that decline says nothing about the same term at another count.
    let mut s = TermStore::new();
    let fact = factorial(&mut s);
    let mut jit = JitEngine::new();

    assert_eq!(jit.apply(&s, fact, &[]), eval::apply_term(&s, fact, &[]));
    assert!(matches!(jit.cache.get(&(fact, 0)), Some(CacheEntry::NotCompilable)));
    assert_eq!(jit.stats.compiled, 0);

    // A later call of the right count compiles normally and is served from its own entry.
    assert_eq!(jit.apply(&s, fact, &[5]).unwrap(), 120);
    assert_eq!(jit.stats.compiled, 1);
    assert!(jit.is_kernel_verified(fact, 1) && !jit.is_kernel_verified(fact, 0));

    // The count-0 decline is cached and served by the interpreter, with the compiled entry beside it.
    assert_eq!(jit.apply(&s, fact, &[]), eval::apply_term(&s, fact, &[]));
    assert_eq!(jit.stats.compiled, 1);

    // An entry that answers a function installs at the count its call passes, not at one.
    let h = source(&mut s, "(lam (x) ((rec f (a b) (if (le a 0) b (f (sub a 1) (add b a)))) (add x 1)))");
    for args in [[3, 4], [0, 9], [-2, 5]] {
        assert_eq!(jit.apply(&s, h, &args), eval::apply_term(&s, h, &args), "{args:?}");
    }
    assert!(jit.is_kernel_verified(h, 2) && !jit.is_kernel_verified(h, 1));
}

#[test]
fn a_term_too_big_as_a_tree_is_interpreted() {
    // Past `compile.rs`'s `MAX_TREE_NODES` as a tree.
    let mut s = TermStore::new();
    let h = crate::testing::test_corpus::doubling(&mut s, 16);
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[3]).unwrap(), 3 << 16);
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (0, 1));
}

#[test]
#[should_panic(expected = "wrong store")]
fn each_installed_entry_has_a_store_of_its_own() {
    // wasmtime panics on a function called with a store that does not own it, the one way it shows ownership.
    let mut s = TermStore::new();
    let mut jit = JitEngine::new();
    let tops = [0, 1].map(|i| source(&mut s, &format!("(lam (x) (add x {i}))")));
    for top in tops {
        jit.apply(&s, top, &[1]).unwrap();
    }
    let [Some(CacheEntry::Compiled(a)), Some(CacheEntry::Compiled(mut b))] = tops.map(|top| jit.cache.remove(&(top, 1))) else {
        panic!("both terms install");
    };
    let _ = a.large.func.call(&mut b.large.store, &[wasmtime::Val::I64(1)], &mut [wasmtime::Val::I64(0)]);
}

#[test]
#[ignore = "about a minute: 10001 installs. Run with --ignored after a change to how an entry is instantiated"]
fn an_engine_installs_more_entries_than_one_store_holds_instances() {
    // wasmtime allows a store 10000 instances. Each entry owns its store, so the entries of an engine are not counted
    // against that, and none is refused as if its proof had failed.
    let mut s = TermStore::new();
    let mut jit = JitEngine::new();
    for i in 0..10_001i64 {
        let top = source(&mut s, &format!("(lam (x) (add x {i}))"));
        assert_eq!(jit.apply(&s, top, &[1]).unwrap(), 1 + i);
    }
    assert_eq!((jit.stats.compiled, jit.stats.verification_failures), (10_001, 0));
}

#[test]
fn first_call_compiles_later_calls_hit_cache() {
    let mut s = TermStore::new();
    let fact = factorial(&mut s);
    let mut jit = JitEngine::new();

    assert_eq!(jit.apply(&s, fact, &[10]).unwrap(), 3628800);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.cache_hits, 1);

    for n in 0..10 {
        assert_eq!(jit.apply(&s, fact, &[n]).unwrap(), eval::apply_term(&s, fact, &[n]).unwrap());
    }
    assert_eq!(jit.stats.compiled, 1, "should not recompile on repeat calls");
    assert!(jit.stats.cache_hits > 1);
}

#[test]
fn division_agrees_with_the_interpreter_at_the_boundary_and_errors_outside_its_domain() {
    // `i64::MIN / -1` and a zero divisor are outside `div`'s domain: `i64.div_s` traps (the quotient overflows `i64`) and
    // the interpreter errors, so both fail. Inside it (the other boundary values) the two answer the same quotient.
    let mut s = TermStore::new();
    let div = source(&mut s, "(lam (a b) (div a b))");

    let mut jit = JitEngine::new();
    for args in [[i64::MIN, -1], [5, 0], [i64::MIN, 0]] {
        assert_eq!(eval::apply_term(&s, div, &args), Err(eval::EvalError::DivisionError), "{args:?}");
        assert!(jit.apply(&s, div, &args).is_err(), "the compiled code must fail at {args:?}");
    }
    for (args, want) in [([i64::MIN, 1], i64::MIN), ([i64::MIN, 2], i64::MIN / 2), ([i64::MAX, -1], -i64::MAX), ([-7, 2], -3), ([0, -1], 0)] {
        assert_eq!(eval::apply_term(&s, div, &args), Ok(want), "{args:?}");
        assert_eq!(jit.apply(&s, div, &args), Ok(want), "{args:?}");
    }
    assert_eq!(jit.stats.compiled, 1, "should have compiled, not fallen back to the interpreter");
}

#[test]
fn kernel_proof_recorded_for_straight_line_and_tail_recursive_terms() {
    // Straight-line, no Rec.
    let mut s = TermStore::new();
    let straight_line = crate::support::samples::straight_line(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, straight_line, &[3, 5]).unwrap(), 6);
    assert!(jit.is_kernel_verified(straight_line, 2));
    assert_eq!(jit.stats.compiled, 1);

    // gcd is Rec-wrapped and tail-recursive (a single self-call in tail
    // position): the gate accepts it.
    let gcd_term = gcd(&mut s);
    assert_eq!(jit.apply(&s, gcd_term, &[48, 18]).unwrap(), 6);
    assert!(jit.is_kernel_verified(gcd_term, 2));
    assert_eq!(jit.stats.compiled, 2);

    // factorial is Rec-wrapped and *not* tail-recursive (the self-call
    // is nested inside a multiplication), but the gate reads leaves with
    // any number of self-calls combined arithmetically, so it accepts it
    // too.
    let fact = factorial(&mut s);
    assert_eq!(jit.apply(&s, fact, &[5]).unwrap(), 120);
    assert!(jit.is_kernel_verified(fact, 1));
    assert_eq!(jit.stats.compiled, 3);
}

#[test]
fn branching_recursion_gets_the_universal_theorem() {
    // Naive Fibonacci's else-branch leaf has two self-calls; the
    // gate accepts it.
    let mut s = TermStore::new();
    let fibonacci = fib(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, fibonacci, &[10]).unwrap(), 55);
    assert!(jit.is_kernel_verified(fibonacci, 1));
    assert_eq!(jit.stats.compiled, 1);
}

#[test]
fn non_capturing_higher_order_terms_now_compile() {
    // Both twice and inc are non-capturing, so compile.rs's known-call
    // closure support (twice becomes a combinator calling `f` through
    // a Wasm table, inc becomes another combinator) now compiles this
    // instead of falling back to the interpreter, and the gate accepts
    // it too.
    let mut s = TermStore::new();
    let applied = twice_inc_5(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, applied, &[]).unwrap(), 7);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(applied, 0));
    assert_eq!(jit.stats.compiled, 1);
}

#[test]
fn a_let_bound_self_recursive_function_compiles_and_is_kernel_verified() {
    // `(let (fact (rec f (n) ..)) (fact 10))` is the application
    // `((lam (g) (g 10)) (rec f (n) ..))` (found via the REPL, see
    // syntax.rs/repl.rs): a named recursive function
    // called through the same combinator table a plain closure value
    // uses. compile.rs handles this (a bug fix -- see its own tests),
    // and the gate accepts it too.
    let mut s = TermStore::new();
    let applied = let_bound_factorial_10(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, applied, &[]).unwrap(), 3628800);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(applied, 0));
}

#[test]
fn a_returned_closure_now_compiles_via_over_application() {
    // The literal lambda `\x. ...` applied to 3, then 4:
    // `unwind_app_spine` can't distinguish this from "the lambda takes
    // 2 arguments" (see `compile::tests::
    // curried_application_is_indistinguishable_from_multi_arg_calls`),
    // and the lambda is declared 1-ary, so this reads as it
    // over-applied by one argument: its own saturated call (on 3) is
    // compiled, and whatever it returns -- one of two
    // *capturing* closures, depending on `x` -- is dispatched via
    // `call_indirect` the same way a closure-typed variable would be
    // (see `compile.rs`'s module docs on over-application). Was
    // previously rejected outright, falling back to the interpreter;
    // now compiles and gets the right, sample-verified answer --
    // *and* the gate accepts this shape too, so it's kernel-verified as well.
    let mut s = TermStore::new();
    let applied = source(&mut s, "((let (x 3) (if (lt 0 x) (lam (y) (add x y)) (lam (y) (sub x y)))) 4)");

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, applied, &[]).unwrap(), 7); // 3 > 0, so 3 + 4
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(applied, 0));
}

#[test]
fn content_addressing_shares_the_cache_across_independently_built_terms() {
    let mut s = TermStore::new();
    let fact_a = factorial(&mut s);
    let fact_b = factorial(&mut s); // rebuilt from scratch, same structure
    assert_eq!(fact_a, fact_b);

    let mut jit = JitEngine::new();
    jit.apply(&s, fact_a, &[6]).unwrap();
    assert_eq!(jit.stats.compiled, 1);
    jit.apply(&s, fact_b, &[7]).unwrap();
    assert_eq!(jit.stats.compiled, 1, "same hash must reuse the compiled entry");
}

#[test]
fn repeated_calls_to_a_capturing_closure_term_stay_correct_and_cached() {
    // The same cached compiled instance gets called many times here
    // (that's the whole point of the cache) -- each call creates a
    // fresh capturing closure, so this exercises the `hp` reset
    // `invoke` does before every call (see compile.rs's own
    // `resetting_hp_between_calls_keeps_memory_bounded_across_many_calls`
    // for the lower-level mechanism this relies on). Not a memory
    // measurement itself (jit.rs has no public way to inspect Wasm
    // linear memory) -- just confirms behavior stays correct and the
    // cache, not recompilation, serves every repeated call.
    let mut s = TermStore::new();
    let h = capturing_closure_loop(&mut s);
    let mut jit = JitEngine::new();

    for i in 0..500 {
        let n = (i % 50) + 1;
        let result = jit.apply(&s, h, &[n, 0]).unwrap();
        let expected = n * (n + 1) / 2; // sum 1..=n
        assert_eq!(result, expected, "mismatch at n={n}");
    }
    assert_eq!(jit.stats.compiled, 1, "should compile once, not once per call");
    assert_eq!(jit.stats.cache_hits, 500);
}

#[test]
fn a_self_recursive_closure_created_and_called_each_iteration_is_kernel_verified() {
    // Same term as capturing_closure_loop above -- rec f n acc = if
    // n <= 0 then acc else f(n-1, (\y. acc+y)(n)) -- but now checked
    // directly against the gate: it accepts a closure *created and
    // called* inside a self-call argument too, not just a closure-typed
    // *parameter*.
    let mut s = TermStore::new();
    let h = capturing_closure_loop(&mut s);
    let mut jit = JitEngine::new();

    assert_eq!(jit.apply(&s, h, &[5, 0]).unwrap(), 15); // sum 1..=5
    assert!(jit.is_kernel_verified(h, 2));
    assert_eq!(jit.stats.compiled, 1);
}

#[test]
fn a_closure_typed_loop_carried_parameter_compiles_and_is_kernel_verified() {
    // `it` is `samples::iterate`, here actually run: a closure-typed
    // *parameter* threaded through every iteration and called
    // (call_indirect) rather than a fresh closure created each
    // iteration (capturing_closure_loop's own shape above). Since `g`
    // is Clo-typed, `it` can't be called directly through jit.apply's
    // plain-i64 args the way gcd/fib/capturing_closure_loop are --
    // there's no way to hand it a real packed closure value from the
    // outside -- so `inc` (a non-capturing literal lambda) is baked in
    // as the initial `g` and wrapped in a fully-applied outer call
    // (`top`), making the whole term closed (arity 0). `is_kernel_verified`
    // below is the gate's `Accepted` for `top`.
    let mut s = TermStore::new();
    let top = closure_typed_loop_carried_parameter_loop(&mut s, 10);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[]).unwrap(), 10); // 0 incremented 10 times
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 0));
}

#[test]
fn a_tail_recursive_loop_compiles_and_is_kernel_verified_once_its_own_closure_parameter_turns_inconsistent() {
    // Same shape as
    // a_closure_typed_loop_carried_parameter_compiles_and_is_kernel_verified
    // just above, with one addition: a dead (never-reached, since
    // `1 < 0` is always false) extra call site `g x 999` for `g` at
    // arity 2, alongside the live, tail-recursive arity-1
    // call. `g` is now called at two arities, but `it` makes no
    // closure value, so the site is read nested: `compile::build` nests the
    // dead call (decision m6′). `jit.apply` installs the folded term (the pipeline folds the dead site away); the
    // dead site itself is gated from the source in `gate_shapes.rs#dead_over_application_sites_are_accepted_from_the_source`.
    let mut s = TermStore::new();
    let it = inconsistent_arity_iterate(&mut s);
    let top = inconsistent_arity_loop_carried_parameter_loop(&mut s, 10);

    let frag = crate::jit::compile::try_compile(&s, it).expect("compiles");
    assert!(!frag.tables.is_empty() && frag.tables.iter().all(|d| d.width != 3), "the dead g x 999 is nested:\n{}", frag.wat());

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[]).unwrap(), 10); // 0 incremented 10 times, same as the baseline shape
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    // What installs is the folded, consistent loop (above), and install rests on the gate's verdict on it.
    assert!(jit.is_kernel_verified(top, 0));
    assert_eq!(jit.stats.compiled, 1);
}

#[test]
fn a_closure_created_in_a_self_call_argument_capturing_a_closure_typed_loop_parameter_compiles_and_gets_a_universal_proof() {
    // Same shape as the model-prover test
    // a_closure_created_in_a_self_call_argument_capturing_a_closure_typed_loop_parameter_gets_a_universal_proof
    // (deleted in the commit `proof: delete the model provers`), run for real here: each iteration creates a
    // fresh closure that captures `g` itself (a Clo-typed value, not
    // an Int). `g x` (a direct call) classifies `g` as Clo-typed at
    // `it`'s own top level; the scan also follows captures, so the call
    // inside the nested lambda would count too.
    let mut s = TermStore::new();
    let it = iterate_creating_a_closure_over_g(&mut s);
    let inc = inc(&mut s);
    let (five, zero) = (source(&mut s, "5"), source(&mut s, "0"));
    let partial = s.app2(it, five, inc);
    let top = s.app(partial, zero);

    let mut jit = JitEngine::new();
    // new_x = g(x) + (g(x)+1) = 2*inc(x)+1 = 2x+3; from x=0: 3, 9,
    // 21, 45, 93 after 1..5 iterations (same derivation as the deleted
    // model-prover test).
    assert_eq!(jit.apply(&s, top, &[]).unwrap(), 93);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
}

#[test]
fn partial_application_of_a_non_capturing_root_compiles_and_is_kernel_verified() {
    // The gate's reading takes this partial application as written (its lambda is read one parameter at a time), so
    // this gets a kernel-checked proof, not just empirical sample verification.
    let mut s = TermStore::new();
    let top = a_pap_non_capturing(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[]).unwrap(), 7);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 0));
}

#[test]
fn partial_application_of_a_capturing_root_compiles_and_is_kernel_verified() {
    // The expanded form's inner lambda captures the root's variable and the outer's argument, a closure
    // the gate covers, so this
    // gets a kernel-checked proof, not just empirical sample
    // verification.
    let mut s = TermStore::new();
    let g = a_pap_capturing(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, g, &[10]).unwrap(), 17); // (3 + 4 + 10)
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(g, 1));
}

#[test]
fn partial_application_of_a_self_recursive_root_compiles_and_is_kernel_verified() {
    // The combinator is partially applied: under-applied by one argument.
    // `expand_recs` expands the rec's under-application (its eta steps checked), so
    // this gets a kernel-checked proof too.
    let mut s = TermStore::new();
    let top = a_pap_of_a_self_recursive_combinator(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[]).unwrap(), 6); // 3*2*1
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 0));
}

#[test]
fn partial_application_of_a_capturing_self_recursive_root_compiles_and_is_kernel_verified() {
    // A capturing root and a self-recursive root in one term, run for real. The combinator at n=3, acc=1 unrolls to
    // acc=6+4z, so top(z) = 6 + 4*z.
    let mut s = TermStore::new();
    let top = a_pap_of_a_capturing_self_recursive_combinator(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[0]).unwrap(), 6);
    assert_eq!(jit.apply(&s, top, &[10]).unwrap(), 46);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 1));
}

#[test]
fn an_over_applied_literal_lambda_returning_a_closure_compiles_and_is_kernel_verified() {
    // Same shape as compile::tests::
    // an_over_applied_literal_lambda_returning_a_closure_compiles_and_matches_interpreter,
    // run through the real cache (compile + sample-verify) rather than
    // raw wasmtime, at both a positive and a negative `a` so both
    // branches get exercised. The gate accepts it too: `f`'s own
    // saturated call returns a closure (the `If` between the two
    // `\c. ...` closures).
    let mut s = TermStore::new();
    let top = over_application_if_between_closures_of_params(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[10, 3, 100]).unwrap(), 113);
    assert_eq!(jit.apply(&s, top, &[-5, 3, 100]).unwrap(), 92);
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 3));
}

// The four shapes below are `testing/test_corpus.rs#inconsistent_arity_*_instance`, the terms that compile.rs's own
// canonical capability tests use too. Each is `is_kernel_verified` end to end:
// the capturing and runtime-chosen instances install as written with their closure calls nested (the two
// `installs_nested` tests below), and the saturating and under-applying instances are folded by the pipeline (the under-applying one drops its dead
// over-application arm) before the gate sees them. The gate's reading of an inconsistent source itself is pinned in
// `gate_shapes.rs#dead_over_application_sites_are_accepted_from_the_source`.

#[test]
fn an_inconsistently_called_parameters_saturating_instance_is_kernel_verified() {
    let mut s = TermStore::new();
    let top = inconsistent_arity_saturating_instance(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[1]).unwrap(), 3);
    assert_eq!(jit.apply(&s, top, &[-1]).unwrap(), 3);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 1));
}

#[test]
fn an_inconsistently_called_parameters_under_applying_instance_is_kernel_verified() {
    // The pipeline installs the folded term; its dead over-application site is gated from the source in
    // `gate_shapes.rs#dead_over_application_sites_are_accepted_from_the_source`.
    let mut s = TermStore::new();
    let top = inconsistent_arity_under_applying_instance(&mut s);

    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[]).unwrap(), 101);
    assert_eq!(jit.stats.interpreted, 0);
    assert!(jit.is_kernel_verified(top, 0));
}

#[test]
fn a_captured_value_through_an_inconsistently_called_parameter_installs_nested() {
    // `f` is called with one argument and with two, so the reading gives its lambda one parameter and `build` nests
    // every closure call of the term as written; the gate proves it (it used to install from the curry, since deleted).
    let mut s = TermStore::new();
    let top = inconsistent_arity_capturing_instance(&mut s);
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[100]).unwrap(), 103);
    assert_eq!(jit.apply(&s, top, &[-7]).unwrap(), -4);
    installs_nested(&mut jit, &s, top);
}

#[test]
fn a_runtime_chosen_literals_own_instance_installs_nested() {
    // As above: the reading gives both literals one parameter, and the gate proves the nested module.
    let mut s = TermStore::new();
    let top = inconsistent_arity_runtime_chosen_instance(&mut s);
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, top, &[1]).unwrap(), 3);
    assert_eq!(jit.apply(&s, top, &[-1]).unwrap(), -1);
    installs_nested(&mut jit, &s, top);
}

/// `top` installed as written, every closure call nested, proved, and agreeing with the interpreter.
fn installs_nested(jit: &mut JitEngine, s: &TermStore, top: Hash) {
    compiled_nested(s, top);
    for a in [-3, 0, 1, 5, 100] {
        assert_eq!(jit.apply(s, top, &[a]), eval::apply_term(s, top, &[a]), "a={a}");
    }
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0));
    assert!(jit.is_kernel_verified(top, 1));
}

#[test]
fn a_known_partial_application_is_installed_specialised_with_a_universal_proof() {
    let (_, s, h) = crate::support::samples::corpus().into_iter().find(|(n, ..)| *n == "partial_application_loop").unwrap();
    let mut jit = JitEngine::new();
    for args in [[0, 0], [1, 0], [5, 3], [100, -7]] {
        assert_eq!(jit.apply(&s, h, &args), eval::apply_term(&s, h, &args), "args={args:?}");
    }
    assert_eq!(jit.stats.compiled, 1);
    assert!(jit.is_kernel_verified(h, 2));
}

/// The goal-1 terms in the gate's fragment, with an argument list of their arity.
fn fragment_terms() -> Vec<(&'static str, fn(&mut TermStore) -> Hash, Vec<i64>)> {
    vec![
        ("inc", crate::support::samples::inc, vec![41]),
        ("doubling_4", |s| crate::testing::test_corpus::doubling(s, 4), vec![3]),
        ("straight_line", crate::support::samples::straight_line, vec![3, 5]),
        ("a_capturing_closure_call", crate::support::samples::a_capturing_closure_call, vec![7]),
        ("a_pap_capturing", crate::support::samples::a_pap_capturing, vec![7]),
    ]
}

#[test]
fn the_gates_verdict_is_final_for_covered_terms() {
    use tatic_wasm::machine::Ins;
    for build in [crate::support::samples::straight_line, crate::support::samples::factorial] {
        let mut s = TermStore::new();
        let h = build(&mut s);
        let n = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
        let crate::jit::compile::Compiled { frag, term: (s, h) } = crate::jit::compile::compile_specialised(&s, h, n, &crate::verify::spec_check::Laws::default()).expect("compiles");
        assert!(JitEngine::prove_install(&s, h, &frag, crate::verify::typing::well_typed(&s, h, frag.arity).unwrap()).is_ok());
        let p = crate::testing::ins_mutate::body_pos(&frag);
        let code = frag.records()[p].expect("the body's record").code.clone();
        let swapped = crate::testing::ins_mutate::mutate(&code, &|i| match i {
            Ins::If(t, e) => Some(Ins::If(e.clone(), t.clone())),
            _ => None,
        });
        assert_ne!(swapped, code);
        // the mutant is not installed: the gate's verdict is the only way in
        let frag = crate::testing::ins_mutate::with_record(frag, p, |e| tatic_wasm::machine::Entry { code: swapped, ..e });
        assert!(JitEngine::prove_install(&s, h, &frag, crate::verify::typing::well_typed(&s, h, frag.arity).unwrap()).is_err());
    }
}

#[test]
fn a_closure_over_applied_through_an_if_agrees_with_the_interpreter() {
    // Found by the s3 spike's fuzzing: the curry's branches (a deleted rewrite) were typed `Clo_1`, the call site `Clo_2`, and
    // composing them panicked in a debug build (a deleted prover's type assert).
    let mut s = TermStore::new();
    let h = source(
        &mut s,
        "(lam (w v) (add ((let (x w) (if (lt -4 0) (lam (y z) ((let (a 0) (lam (b) ((let (c 1) (lam (d) 0)) 0))) 0)) (lam (y z) 0))) v (sub 0 23)) (let (q (lam (a b) (add a b))) (if (lt 0 1) (q 1 2) (q 1)))))",
    );
    let mut jit = crate::jit::JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[1, 2]), eval::apply_term(&s, h, &[1, 2]));
}

#[test]
fn closure_shapes_that_only_the_deleted_model_provers_tests_compiled_still_compile_and_agree() {
    // Each term compiled in a test of the deleted model provers (`try_compile(..).is_some()` beside a proof) and has
    // no twin in the jit's own tests; the last two are the arity-conflation pair whose only test was the prover's
    // decline, here read through the gate's verdict.
    let terms: &[(&str, &[&[i64]], bool)] = &[
        ("((rec f (n) (if (le n 1) 1 (mul n (f (sub n 1))))) 10)", &[&[]], true),
        ("(let (g (let (x 3) (let (k (lam (y) (add x y))) k))) (g 4))", &[&[]], true),
        ("(let (h (let (f (lam (y) (add y 1))) (let (k (lam (x) (f (f x)))) k))) (h 5))", &[&[]], true),
        ("(lam (z) (let (g2 (let (x 3) (let (k (lam (y) (add (add x y) z))) k))) (g2 4)))", &[&[-5], &[0], &[100]], true),
        ("(lam (cb) (add (cb 1) (let (h (lam (y) cb)) (h 5))))", &[&[3]], false),
        (
            "(lam (w) ((let (g (if (lt 0 w) (lam (y) (add y 1)) (lam (z) (sub z 1)))) (lam (x) (g x))) 5))",
            &[&[-1], &[1]],
            true,
        ),
        ("(rec f (n) (if (le n 0) 0 (add (let (y 5) (add n y)) (f (sub n 1)))))", &[&[0], &[4]], true),
        (
            "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (let (g (let (x n) (let (k (lam (y) (add (add x y) acc))) k))) (g 4)))))",
            &[&[3, 0]],
            true,
        ),
    ];
    for (src, arg_sets, verified) in terms {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        assert!(crate::jit::compile::compile_specialised(&s, h, arg_sets[0].len(), &crate::verify::spec_check::Laws::default()).is_some(), "{src} no longer compiles");
        for args in *arg_sets {
            let mut jit = crate::jit::JitEngine::new();
            assert_eq!(jit.apply(&s, h, args), eval::apply_term(&s, h, args), "{src} at {args:?}");
            // `apply` falls back to the interpreter, so agreement alone proves nothing about the gate: pin its verdict
            // (the `cb` term is declined today, and only its agreement is asserted).
            if *verified {
                assert!(jit.is_kernel_verified(h, args.len()), "{src} at {args:?}: the gate no longer accepts it");
            }
        }
    }
    let conflated = "(lam (x) (let (g (if (eq x 0) (let (p x) (let (k (lam (a) (if (eq a 0) (lam (b) b) (lam (b) (add a b))))) k)) (lam (y) (add y 1)))) (g 5)))";
    let twin = "(lam (x) (let (g (if (eq x 0) (let (p x) (let (k (lam (a) (add a p))) k)) (lam (y) (add y 1)))) (g 5)))";
    for (src, verified) in [(conflated, false), (twin, true)] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        for args in [[0], [1]] {
            let mut jit = crate::jit::JitEngine::new();
            assert_eq!(jit.apply(&s, h, &args), eval::apply_term(&s, h, &args), "{src} at {args:?}");
            // The gate reads the pair differently: the conflated term (branches of different arity under one
            // call) must never be accepted, its twin (one arity) is.
            assert_eq!(jit.is_kernel_verified(h, args.len()), verified, "{src} at {args:?}");
        }
    }
}

#[test]
fn fragment_terms_install() {
    for (name, build, args) in fragment_terms() {
        let mut s = TermStore::new();
        let h = build(&mut s);
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s, h, &args), eval::apply_term(&s, h, &args), "{name}");
        assert_eq!(jit.stats.compiled, 1, "{name} should install");
        assert!(jit.is_kernel_verified(h, args.len()), "{name}");
    }
}

#[test]
fn an_operand_if_installs_through_the_gate() {
    const TEXT: &str = "(lam (a b) (add 1 (if (lt a b) a b)))";
    // the gate's check needs the big stack; the store and fragment are built on that thread
    let verdict = std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(|| {
            let mut s = TermStore::new();
            let h = crate::support::samples::source(&mut s, TEXT);
            let c = crate::jit::compile::compile_specialised(&s, h, 2, &crate::verify::spec_check::Laws::default()).unwrap();
            crate::gate::gate(tatic_wasm::wasm::table(), &c.term.0, c.term.1, &c.frag)
        })
        .unwrap()
        .join()
        .unwrap();
    // the kernel fallback installs either way, so the verdict is what pins the gate reading the operand `If`
    assert!(matches!(verdict, crate::gate::Verdict::Accepted), "{verdict:?}");
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, TEXT);
    let mut jit = JitEngine::new();
    for args in [[1, 2], [5, 3], [-4, -4]] {
        assert_eq!(jit.apply(&s, h, &args), eval::apply_term(&s, h, &args), "args={args:?}");
    }
    assert_eq!(jit.stats.compiled, 1);
}

#[test]
fn a_tail_loop_of_a_million_iterations_installs_and_runs() {
    // The loop form keeps the Wasm stack flat: a million iterations run through `br $top`.
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (add acc n))))");
    let mut jit = JitEngine::new();
    let n = 1_000_000i64;
    assert_eq!(jit.apply(&s, h, &[n, 0]), Ok(n * (n + 1) / 2));
    assert_eq!(jit.stats.compiled, 1);
    let wat = crate::jit::compile::try_compile(&s, h).unwrap().wat();
    assert!(wat.contains("br $top"), "{wat}");
    assert!(!wat.contains("return_call $f"), "{wat}");
}


/// `samples::mixed_arity_closure_loop` at the old bench length: a two-binder closure called at two arities, so the
/// reading gives it one parameter and `build` nests its calls: `h` installs as written and the gate proves it (it used
/// to install from the curry, since deleted, run `2026-11-18-s2-bench-pair`).
#[test]
fn the_mixed_arity_closure_loop_installs_nested_through_the_gate() {
    use crate::support::samples::mixed_arity_closure_loop;
    // the gate's check needs the big stack; the store and fragment are built on that thread
    let (specialised, verdict) = std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(|| {
            let mut s = TermStore::new();
            let h = mixed_arity_closure_loop(&mut s, 150);
            let c = crate::jit::compile::compile_specialised(&s, h, 0, &crate::verify::spec_check::Laws::default()).expect("compiles");
            let verdict = crate::gate::gate(tatic_wasm::wasm::table(), &c.term.0, c.term.1, &c.frag);
            (c.term.1 != h, verdict)
        })
        .unwrap()
        .join()
        .unwrap();
    let mut s = TermStore::new();
    let h = mixed_arity_closure_loop(&mut s, 150);
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[]).unwrap(), 150);
    let installs = jit.stats.compiled == 1 && jit.is_kernel_verified(h, 0);
    println!("installs={installs} specialised={specialised} verdict={verdict:?}");
    assert!(installs);
    assert!(!specialised);
    let reach = crate::gate::reach::closures(&s, h).expect("read");
    assert!(reach.nested.iter().flatten().any(|&n| n), "{:?}", reach.nested);
    assert!(matches!(verdict, crate::gate::Verdict::Accepted), "{verdict:?}");
}

/// A `rec` closure value called at two arities is not read as written (a `Rec` takes its whole chain, and one call gives it less): the `Rec`
/// expansion expands it at both (k = 0 and k = 1) with one eta step, and the expanded term installs.
#[test]
fn a_rec_value_called_at_two_arities_installs_expanded() {
    const TEXT: &str = "(lam (pick) (let (f (if (lt 0 pick) (rec g (a b) (if (le a 0) b (g (sub a 1) (add b 1)))) (rec g (a b) (if (le a 0) b (g (sub a 1) (add b 2)))))) (if (lt 0 pick) (f 100 2) (let (h (f 1)) (h 3)))))";
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, TEXT);
    assert!(crate::jit::compile::compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).is_some());
    let mut jit = JitEngine::new();
    for pick in [1, -1] {
        assert_eq!(jit.apply(&s, h, &[pick]), eval::apply_term(&s, h, &[pick]), "pick={pick}");
    }
    assert_eq!((jit.stats.compiled, jit.stats.interpreted), (1, 0));
}

/// `specialise` contracts `(\u. ..) 5`, and its `sp.term` is still mixed-arity: the specialised term installs as it
/// stands, its calls nested (until 2026-12-15 `a_specialised_term_that_needs_the_curry_installs`: it needed the curry, since deleted).
#[test]
fn a_specialised_mixed_arity_term_installs_nested() {
    const TEXT: &str = "(lam (k) (let (u 5) (let (f (lam (a b) (add (add (add k a) b) u))) (if (lt 0 k) (f 1 2) (let (h (f 1)) (h 2))))))";
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, TEXT);
    let sp = crate::jit::specialise::specialise(&s, h, &crate::verify::spec_check::Laws::default());
    assert!(!sp.trace.is_empty());
    let c = crate::jit::compile::compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).expect("compiles");
    let (st, t) = c.term;
    assert_eq!(t, sp.term, "the compiled term is not the specialised term");
    let reach = crate::gate::reach::closures(&st, t).expect("read");
    assert!(reach.nested.iter().flatten().all(|&n| n) && reach.nested.iter().any(|o| !o.is_empty()), "{:?}", reach.nested);
    let mut jit = JitEngine::new();
    for k in [100, -7] {
        assert_eq!(jit.apply(&s, h, &[k]), eval::apply_term(&s, h, &[k]), "k={k}");
    }
    assert_eq!(jit.stats.compiled, 1);
}

/// An ill-typed mixed-arity term (`f 1` is a closure added to an `Int`) is refused by the reading's number marks, so
/// no candidate of `compile_specialised` compiles and it is never run compiled (until 2026-12-15
/// `an_ill_typed_mixed_arity_term_is_declined_after_the_curry`: it compiled after the curry and the typing gate, which
/// the reading now comes before, declined it). The lambda captures `k`, so `specialise` keeps `f` abstract (a closed
/// `\a b. a + b` is inlined and the term compiles).
#[test]
fn an_ill_typed_mixed_arity_term_is_refused_by_the_reading() {
    const TEXT: &str = "(lam (k) (let (f (lam (a b) (add (add a b) k))) (add (f 1) (f 1 2))))";
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, TEXT);
    assert!(crate::verify::typing::well_typed(&s, h, 1).is_none());
    assert!(crate::gate::reach::closures(&s, h).is_err());
    assert!(crate::jit::compile::compile_specialised(&s, h, 1, &crate::verify::spec_check::Laws::default()).is_none());
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[3]), eval::apply_term(&s, h, &[3]));
    assert_eq!((jit.stats.declined_ill_typed, jit.stats.compiled, jit.stats.interpreted), (0, 0, 1));
}

/// A width-2 closure reaches a width-1 `CallUnknown` through a `let` (a `CallKnown` argument) in a module that is not
/// unary: it used to compile flat and trap at `n = 1000`, which the gate cannot see (fixed by the gate's reading,
/// `reach::closures`, run first by `build`). It now compiles as written (or is interpreted) and agrees with `eval` on every input.
#[test]
fn a_width_two_closure_reaching_a_width_one_call_through_a_flow_does_not_trap() {
    const TEXT: &str = "(lam (n) ((rec f (k m) (if (le k 0) 0 (add (if (eq m 1000) (let (g (if (eq m 5) (lam (x y) (add x y)) (lam (x y) (mul x y)))) (let (r (g 1)) (r 2))) m) (f (sub k 1) m)))) 3 n))";
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, TEXT);
    let mut jit = JitEngine::new();
    for n in (0..17).chain([1000]) {
        let got = jit.apply(&s, h, &[n]);
        assert!(got.is_ok(), "n={n}: {got:?}");
        assert_eq!(got, eval::apply_term(&s, h, &[n]), "n={n}");
    }
}

/// Compiles `h` at the count it writes and asserts the installed term is `h` as written, no rewrite of it, read with every closure call
/// nested (`Reach::nested`) and at least one such call; returns the fragment. The typing gate is not consulted.
pub(crate) fn compiled_nested(s: &TermStore, h: Hash) -> crate::jit::compile::CompiledFragment {
    let c = crate::jit::compile::compile_specialised(s, h, crate::jit::shape::peel(s, h).map_or(0, |p| p.0), &crate::verify::spec_check::Laws::default()).expect("compiles");
    assert_eq!(c.term.1, h, "compiled from a rewrite");
    let reach = crate::gate::reach::closures(s, h).expect("read");
    assert!(reach.nested.iter().flatten().all(|&n| n) && reach.nested.iter().any(|o| !o.is_empty()), "{:?}", reach.nested);
    c.frag
}

/// Compiles `h` at the count it writes and asserts the installed term is the `Rec` expansion of one of `compile_candidate`'s bases (the checked
/// specialisation of `applied(h, n)` or it), not either base itself; returns the fragment. The typing gate is not consulted.
pub(crate) fn compiled_from_the_expansion(s: &TermStore, h: Hash) -> crate::jit::compile::CompiledFragment {
    let n = crate::jit::shape::peel(s, h).map_or(0, |p| p.0);
    let c = crate::jit::compile::compile_specialised(s, h, n, &crate::verify::spec_check::Laws::default()).expect("compiles");
    let (a_store, a) = crate::verify::spec_check::applied(s, h, n).expect("closed");
    let sp = crate::jit::specialise::specialise(&a_store, a, &crate::verify::spec_check::Laws::default());
    let expanded = [crate::jit::specialise::expand_recs(&sp.store, sp.term), crate::jit::specialise::expand_recs(&a_store, a)];
    assert!(expanded.iter().flatten().any(|ex| ex.term == c.term.1), "the compiled term is not the expansion's");
    c.frag
}

#[test]
fn the_review_focus_shapes_agree_with_eval() {
    // Agreement with eval, and the path each shape takes today (checked 2026-11-19): shape 1 is declined (no
    // fragment compiles), shape 4 is saturated by `specialise` (no expansion), shapes 2, 3 and 5 install the `Rec` expansion of a
    // base. A regression that stops expanding fails the path assert, not only the agreement one.
    #[derive(Clone, Copy)]
    enum Path {
        Declined,
        Saturated,
        Expanded,
    }
    use Path::*;
    let shapes: [(&str, Path, &[&[i64]]); 5] = [
        ("(rec f (a b) (if (le a 0) b (let (h (f (sub a 1))) (h b))))", Declined, &[&[3, 1], &[0, 5]]),
        ("(lam (c) (let (g (if (lt 0 c) (R2 3) (R2 4))) (g 1)))", Expanded, &[&[-1], &[1]]),
        ("(lam (z) (let (g (R2 z)) (add (g 1) (g 2))))", Expanded, &[&[0], &[3]]),
        ("(lam (z) (let (mk (lam (u) (R2 u))) (mk z 5)))", Saturated, &[&[0], &[3]]),
        (
            "(lam (x) (let (h ((rec f (n acc) (if (le n 0) (add acc x) (f (sub n 1) (mul n acc)))) x)) (h 1)))",
            Expanded,
            &[&[-2], &[0], &[3]],
        ),
    ];
    for (src, path, inputs) in shapes {
        let src = crate::testing::test_corpus::expand_shorthand(src);
        let mut s = TermStore::new();
        let h = source(&mut s, &src);
        match path {
            Declined => assert!(crate::jit::compile::compile_specialised(&s, h, inputs[0].len(), &crate::verify::spec_check::Laws::default()).is_none(), "{src} now compiles"),
            Expanded => {
                compiled_from_the_expansion(&s, h);
            }
            Saturated => {
                let n = inputs[0].len();
                let c = crate::jit::compile::compile_specialised(&s, h, n, &crate::verify::spec_check::Laws::default()).expect("compiles");
                let (a_store, a) = crate::verify::spec_check::applied(&s, h, n).expect("closed");
                assert_eq!(c.term.1, crate::jit::specialise::specialise(&a_store, a, &crate::verify::spec_check::Laws::default()).term, "{src}: not the specialised term");
            }
        }
        let mut jit = JitEngine::new();
        for args in inputs {
            assert_eq!(jit.apply(&s, h, args).unwrap(), eval::apply_term(&s, h, args).unwrap(), "{src} at {args:?}");
        }
    }
}
