use super::*;

/// The term the JIT proves for `h`: what `compile_specialised` compiled (its curried or specialised form), else `h`
/// itself. A raw partial application has no closure proof (the prover declines it, spec D3), so the tests that took one
/// prove the pipeline's term instead.
fn pipeline_term(s: TermStore, h: Hash) -> (TermStore, Hash) {
    match compile::compile_specialised(&s, h).expect("the pipeline should compile this term").specialised {
        Some(st) => st,
        None => (s, h),
    }
}

#[test]
fn twice_inc_5_gets_a_kernel_checked_closure_proof() {
    // The higher-order demo term main.rs uses: a
    // closed (arity 0), non-recursive expression combining two
    // non-capturing combinators.
    let mut s = TermStore::new();
    let applied = twice_inc_5(&mut s);

    let proof = prove_closure_expr(&s, applied).expect("(twice inc) 5 should get a closure proof");
    assert_eq!(proof.arity, 0);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    // Also actually compiles -- the proof and the compiler agree on
    // this term being in scope.
    assert!(compile::try_compile(&s, applied).is_some());
}

#[test]
fn twice_alone_gets_a_kernel_checked_closure_proof() {
    // twice itself, standalone: f is a closure-typed parameter (always
    // called with 1 argument), x a plain Int parameter.
    let mut s = TermStore::new();
    let t = twice(&mut s);

    let proof = prove_closure_expr(&s, t).expect("twice alone should get a closure proof");
    assert_eq!(proof.arity, 2);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn a_directly_called_self_recursive_combinator_gets_a_closure_proof() {
    // A direct static call to a self-recursive combinator,
    // the App-root `Term::Rec` branch (mirroring the `Term::Abs`
    // direct-call path `twice_inc_5` already exercises): the call is
    // postulated opaque either way, so widening the pattern needed no
    // new proof machinery.
    let mut s = TermStore::new();
    let applied = source(&mut s, "((rec f (n) (if (le n 1) 1 (mul n (f (sub n 1))))) 10)");

    let proof = prove_closure_expr(&s, applied).expect("fact(10) should get a closure proof");
    assert_eq!(proof.arity, 0);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, applied).is_some());
}

#[test]
fn a_self_recursive_combinator_used_as_a_value_gets_a_closure_proof() {
    // `(let (fact (rec f (n) ..)) (fact 10))` is `((lam (g) (g 10)) fact)`
    // (found via the REPL -- see syntax.rs/repl.rs, and
    // jit::tests::a_let_bound_self_recursive_function_compiles_and_is_kernel_verified
    // for the same shape checked directly against jit.rs): `fact`
    // itself, a bare `Term::Rec` value, gets registered
    // (`ClosureCombinators::register`) the same way a non-recursive
    // literal does, then called through the closure-typed
    // parameter of `(lam (g) (g 10))` via call_indirect.
    let mut s = TermStore::new();
    let applied = let_bound_factorial_10(&mut s);

    let proof = prove_closure_expr(&s, applied).expect("((lam (g) (g 10)) fact) should get a closure proof");
    assert_eq!(proof.arity, 0);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, applied).is_some());
}

#[test]
fn a_partially_applied_self_recursive_combinator_used_as_a_value_gets_a_closure_proof() {
    // A 2-ary self-recursive combinator applied to 3 (under-applied by one
    // arg) and passed to `\g. g 1`. The prover declines the raw partial
    // application, so this proves the term the pipeline compiles: the
    // curried form `compile_specialised` hands `try_compile`.
    let mut s = TermStore::new();
    let top = a_pap_of_a_self_recursive_combinator(&mut s);
    let (s, top) = pipeline_term(s, top);

    let proof = prove_closure_expr(&s, top)
        .expect("a partially applied self-recursive combinator used as a value should get a closure proof");
    assert_eq!(proof.arity, 0);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, top).is_some());
}

#[test]
fn partial_application_of_a_capturing_self_recursive_combinator_gets_a_closure_proof() {
    // The combinator captures z from the *enclosing* scope (not one of its
    // own parameters) and is itself partially applied (one arg short),
    // passed to `\g. g 1` as before; the pipeline's term is proved.
    let mut s = TermStore::new();
    let top = a_pap_of_a_capturing_self_recursive_combinator(&mut s);
    let (s, top) = pipeline_term(s, top);

    let proof = prove_closure_expr(&s, top).expect(
        "a partially applied self-recursive combinator that also captures an outer variable should get a closure proof",
    );
    assert_eq!(proof.arity, 1);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, top).is_some());
}

#[test]
fn inconsistent_call_arity_for_a_parameter_is_still_out_of_scope_for_the_closure_proof() {
    // `f`, a *parameter*, called with
    // inconsistent arities (1 then 2) at different call sites.
    // Unrelated to partial application of a *literal lambda* (see
    // a_partially_applied_literal_lambda_used_as_a_value_gets_a_closure_proof
    // below for that, now-covered, case): param_types_for declines to
    // classify an inconsistently-called parameter as `Clo`-typed at
    // all (mapping `ArityUse::Inconsistent` to `None`, exactly like
    // an absent entry), so `denote_closure`'s own purely-structural
    // classification -- which has no way to reason about a call
    // whose outcome depends on which concrete value `f` turns out to
    // be at runtime, not on term shape alone -- still can't make
    // sense of either call site here.
    //
    // `compile::try_compile` does not agree this is out of scope,
    // though: the shape holds no closure value, so its module is unary
    // and compiles with the calls nested. That's an intentional,
    // expected gap, not a regression -- extending kernel-checked proof
    // coverage to it is
    // separately scoped future work (see `docs/related-work/` §9's own
    // notes on why it doesn't fit this file's existing, purely
    // structural methodology), not a byproduct of compile.rs alone
    // accepting more terms.
    let mut s = TermStore::new();
    let g = inconsistent_arity_parameter(&mut s);

    assert!(prove_closure_expr(&s, g).is_none());
}

#[test]
fn a_partially_applied_literal_lambda_used_as_a_value_gets_a_closure_proof() {
    // `(\x y. x + y) 3` is under-applied by one argument, then passed to
    // `\g. g 4`. The specialiser reduces the pipeline's term to arithmetic,
    // so this proves the hand-written curried form: `\x. I (\y. ..)` is
    // denoted as a Clo-typed value, then completed through the caller's own
    // call_indirect like any other Clo-typed argument.
    let mut s = TermStore::new();
    let top = source(&mut s, "(let (g (let (x 3) (let (k (lam (y) (add x y))) k))) (g 4))");
    assert_eq!(eval::apply_term(&s, top, &[]).unwrap(), 7);

    let proof = prove_closure_expr(&s, top).expect("a partially applied literal lambda used as a value should get a closure proof");
    assert_eq!(proof.arity, 0);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    // Also actually compiles, and the two readings agree on scope.
    assert!(compile::try_compile(&s, top).is_some());
}

#[test]
fn a_partially_applied_literal_lambda_with_mixed_parameter_types_gets_a_closure_proof() {
    // `twice`'s own param_types are [None(x), Some(1)(f)] (mixed: x plain
    // Int, f closure-typed), unlike the add-based test above where both
    // parameters happen to be Int. Supplying only `f` (`inc`) leaves the
    // closure `\x. ..`, written curried; `\h. h 5` then completes it with `x`.
    let mut s = TermStore::new();
    let top = source(&mut s, "(let (h (let (f (lam (y) (add y 1))) (let (k (lam (x) (f (f x)))) k))) (h 5))");
    assert_eq!(eval::apply_term(&s, top, &[]).unwrap(), 7);

    let proof = prove_closure_expr(&s, top).expect("a partially applied combinator with mixed parameter types should get a closure proof");
    assert_eq!(proof.arity, 0);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, top).is_some());
}

#[test]
fn a_partially_applied_capturing_literal_lambda_used_as_a_value_gets_a_closure_proof() {
    // The shape of
    // compile::tests::partial_application_of_a_capturing_literal_lambda_compiles,
    // written curried (the specialiser reduces the pipeline's term to
    // arithmetic): the closure `\y. x + y + z` captures `z` from the
    // enclosing scope.
    let mut s = TermStore::new();
    let g = source(&mut s, "(lam (z) (let (g2 (let (x 3) (let (k (lam (y) (add (add x y) z))) k))) (g2 4)))");
    for z in [-5, 0, 100] {
        assert_eq!(eval::apply_term(&s, g, &[z]).unwrap(), 7 + z);
    }

    let proof = prove_closure_expr(&s, g).expect("a partially applied capturing literal lambda used as a value should get a closure proof");
    assert_eq!(proof.arity, 1);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, g).is_some());
}

#[test]
fn if_branches_with_different_pap_extra_arity_are_not_conflated_into_a_false_proof() {
    // `(\p. I (\a. ..)) x`, the curried form of the two-parameter literal
    // `\p a. ..` under-applied by one argument, has remaining shape Clo_2
    // (`a`, then `b`: its saturated call is itself a Clo_1, not Int, and
    // `value_arity` folds that arity in) -- not Clo_1.
    //
    // The top term puts that Clo_2 value in one arm of an `If` whose other
    // arm, `\y. y + 1`, is a genuine, unrelated Clo_1 -- and then calls
    // the result with a single argument, as if it were uniformly
    // Clo_1. Before the fix this compiled to a claimed *universal*
    // (`refl`-based) kernel proof despite the two branches genuinely
    // disagreeing in arity; the kernel itself can't catch this,
    // because `Clo_k` is a literal Pi type family, so a wrong-but-
    // internally-consistent arity still typechecks on its own. The fix
    // must make this decline instead.
    let mut s = TermStore::new();
    let top = source(
        &mut s,
        "(lam (x) (let (g (if (eq x 0) (let (p x) (let (k (lam (a) (if (eq a 0) (lam (b) b) (lam (b) (add a b))))) k)) (lam (y) (add y 1)))) (g 5)))",
    );

    assert!(
        prove_closure_expr(&s, top).is_none(),
        "the two If branches genuinely differ in arity (Clo_2 vs Clo_1); \
         claiming a universal proof here would be unsound"
    );

    // The same term with a Clo_1 in the first branch proves, so the decline above is the branch comparison.
    let twin = source(&mut s, "(lam (x) (let (g (if (eq x 0) (let (p x) (let (k (lam (a) (add a p))) k)) (lam (y) (add y 1)))) (g 5)))");
    check_closed_closure_proof(&s, twin, &[0], 5);
}

#[test]
fn over_application_of_a_literal_lambda_is_still_out_of_scope_for_the_closure_proof() {
    // A two-parameter literal lambda called with three arguments -- rejected by
    // denote_closure's own args.len() > arity check (proof.rs has no
    // fragment for over-application at all, unlike compile.rs, which
    // now compiles the shape -- see lower_wat.rs's module docs and
    // compile::tests::an_over_applied_literal_lambda_returning_a_closure_compiles_and_matches_interpreter
    // -- though not *this* term specifically: the lambda's body is a plain
    // `Int`, never a further closure, so this one is genuinely
    // ill-typed and would only ever be trusted via jit.rs's own
    // sample verification, never a kernel-checked proof).
    let mut s = TermStore::new();
    let over_applied = source(&mut s, "((let (x 1) (lam (y) (add x y))) 2 3)");

    assert!(prove_closure_expr(&s, over_applied).is_none());
}

#[test]
fn calling_a_literal_lambda_whose_own_body_picks_between_two_closures_gets_a_closure_proof() {
    // The same term compile.rs's own
    // a_capturing_closure_compiles_and_matches_interpreter test uses.
    // The picker (the literal lambda whose own body is the If) is
    // *directly called* (a fully-saturated application of a
    // literal lambda) -- `call_ref`'s own postulated type used to
    // always assume a directly-called combinator returns `Int`,
    // causing the call's claimed `Int` type to fail `\g. g 5`'s own
    // `.clo()?` check where it's used as `g`. `call_ref` now consults
    // `combinator_return_type` for its own return type instead of
    // universally assuming `Int` -- correctly classifying the picker's
    // body (an `If` between two closures) as `Clo`-typed, without
    // `call_ref` itself ever denoting the picker's own body -- so this
    // now gets a genuine kernel-checked proof.
    let mut s = TermStore::new();
    let f = calls_a_capturing_closure_picked_by_if(&mut s);

    assert!(compile::try_compile(&s, f).is_some(), "compile.rs should compile this via closure conversion");
    let proof = prove_closure_expr(&s, f).expect("picker's own Clo-typed body should now be reachable through call_ref");
    assert_eq!(proof.arity, 1);
    kernel::check_in(&proof.globals, &Ctx::new(), &proof.proof, &kernel::id(proof.result_ty, proof.denotation, proof.denotation))
        .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn a_literal_lambda_picking_between_two_different_arity_closures_is_out_of_scope() {
    // Same shape as the test above, except the picker's own `else`
    // branch now has arity *2*, not 1: `Clo`, before the
    // arity-indexed `Clo_k` refactor (`docs/types.md` section 7), was a
    // single, arity-blind kernel type, so this exact shape would have
    // kernel-*typechecked* under the old scheme (`ite_clo : Int -> Clo
    // -> Clo -> Clo` accepts any two `Clo`-typed branches, whatever
    // their underlying arity) while being genuinely unsound --
    // `\g. g 5`'s own `g 5` call commits to arity 1, silently wrong
    // whenever `picker` actually took the `else` branch. Both
    // `return_type_of`'s own arity-consistency check (in
    // `combinator_return_type`'s classification of `picker`'s body)
    // and, independently, `kernel::check`'s definitional-inequality
    // between `Clo_1` and `Clo_2` now reject this -- `call_ref` falls
    // back to assuming `picker`'s call is plain `Int`-typed (the
    // classifier can't determine a single consistent arity), which
    // then fails `\g. g 5`'s own `.clo()?` check on `g`, so
    // `prove_closure_expr` returns `None` rather than a
    // kernel-"verified" but unsound proof.
    let mut s = TermStore::new();
    let f = source(&mut s, "(lam (x) (let (g (let (x2 x) (if (lt 0 x2) (lam (y) (add x2 y)) (lam (y z) (sub (sub x2 y) z))))) (g 5)))");

    assert!(
        prove_closure_expr(&s, f).is_none(),
        "an If between two different-arity closures should be rejected, not accepted as a single blind Clo"
    );
}

#[test]
fn an_over_applied_literal_lambda_returning_a_closure_gets_a_closure_proof() {
    // Same shape as compile::tests::
    // an_over_applied_literal_lambda_returning_a_closure_compiles_and_matches_interpreter/
    // jit::tests::an_over_applied_literal_lambda_returning_a_closure_compiles_and_is_kernel_verified.
    // Unlike the test above (a directly-called combinator's own
    // Clo-typed result used as a *value*), this is genuine
    // over-application: `f`'s own saturated call (`f a b`) is
    // denoted first via `call_ref` (now correctly `Clo`-typed, same
    // classifier), then dispatched on the extra argument `c`
    // directly, exactly the way calling a closure-typed variable
    // already denotes.
    let mut s = TermStore::new();
    let top = over_application_if_between_closures_of_params(&mut s);

    assert_eq!(eval::apply_term(&s, top, &[10, 3, 100]).unwrap(), 113, "interpreter sanity check");
    assert_eq!(eval::apply_term(&s, top, &[-5, 3, 100]).unwrap(), 92, "interpreter sanity check");

    let proof = prove_closure_expr(&s, top).expect("an over-applied literal lambda returning a closure should get a proof");
    assert_eq!(proof.arity, 3);
    kernel::check_in(&proof.globals, &Ctx::new(), &proof.proof, &kernel::id(proof.result_ty, proof.denotation, proof.denotation))
        .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn a_capturing_closure_used_as_a_value_gets_a_closure_proof() {
    // `\y. x + y` captures `x`, g's
    // own parameter, and is used as a plain *value* (an argument to
    // `\h. h 5`), not directly called -- exercises
    // ClosureCombinators::register's mk_clo_ref path and
    // build_env_expr together with the pre-existing
    // call-through-a-parameter path, unmodified.
    let mut s = TermStore::new();
    let g = source(&mut s, "(lam (x) (let (h (lam (y) (add x y))) (h 5)))");

    let proof = prove_closure_expr(&s, g).expect("a capturing closure used as a value should get a proof now");
    assert_eq!(proof.arity, 1);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    for x_val in [-5, 0, 1, 42] {
        let interpreted = eval::apply_term(&s, g, &[x_val]).unwrap();
        assert_eq!(interpreted, x_val + 5, "sanity check on the term itself, not the proof");
    }
}

#[test]
fn a_directly_called_capturing_closure_gets_a_closure_proof() {
    // `\y. x + y` captures the enclosing function's own `x`, and
    // is called *directly* (a literal lambda in function position),
    // exercising call_ref's new Env-prefixed signature and
    // build_env_expr in the direct-call branch of denote_closure.
    let mut s = TermStore::new();
    let g = a_capturing_closure_call(&mut s);

    let proof = prove_closure_expr(&s, g).expect("a directly called capturing closure should get a proof now");
    assert_eq!(proof.arity, 1);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn a_capture_of_a_closure_typed_value_gets_a_closure_proof() {
    // `cb 1` makes g's own
    // scan recognize `cb` as closure-typed (Some(1)); `\y. cb`
    // separately captures that same `cb`. `build_env_expr`'s own
    // capture signature (`capture_sig`) now lets `Env`/`mk_env` hold
    // a `Clo`-typed slot honestly, rather than assuming every capture
    // is `Int` -- so this gets a proof.
    //
    // Note what this proof is (and isn't) claiming: `h`'s own call
    // (`h 5`, through `call_ref`, which -- like every opaque call in
    // this fragment -- always postulates an `Int` return) is used as
    // the `Prim::Add`'s own second operand, denoted `Int` accordingly.
    // The concrete closure actually bound to `h` here (`\y. cb`)
    // returns a `Clo`, not an `Int`, so this particular term always
    // errors at runtime on both readings (confirmed: interpreted and
    // compiled both return `Err(TypeError)`) -- but the proof was
    // never a runtime-correctness certificate to begin with: it's a
    // `refl` argument that both readings compose the *same* postulated
    // symbols identically, which holds regardless of what those
    // symbols are later found to compute. `jit.rs`'s own sample-based
    // `verify()` independently agrees this term is "verified" too,
    // in exactly the same weak sense (`Err == Err`) -- consistent,
    // not contradictory, and the same honest limitation `call_ref`'s
    // own always-`Int`-return assumption already has everywhere else
    // in this fragment.
    let mut s = TermStore::new();
    let g = source(&mut s, "(lam (cb) (add (cb 1) (let (h (lam (y) cb)) (h 5))))");

    let proof =
        prove_closure_expr(&s, g).expect("a capture of a closure-typed value should get a closure proof");
    assert_eq!(proof.arity, 1);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, g).is_some());
}

#[test]
fn a_whole_functions_result_being_a_closure_now_gets_a_closure_proof() {
    // An `If` choosing between two
    // closures was already covered (denote_closure's own `Term::If`
    // via `ite_clo` -- see
    // a_closure_typed_ifs_own_result_used_as_a_value_gets_a_closure_proof
    // below), but `prove_closure_expr`'s own *top-level* call still
    // hardcoded `.int()?`, rejecting this term for an orthogonal
    // reason: `f`'s own body (the whole function's result) denotes as
    // `Clo`, not `Int`. Now that `Clo` is arity-indexed (`Clo_k`),
    // `prove_closure_expr` picks `result_ty` from `denote_closure`'s
    // own `Denoted` tag instead of assuming `Int` -- `Clo_1` here,
    // both `inc`s sharing arity 1 -- so this is now proven, not
    // rejected.
    let mut s = TermStore::new();
    let f = source(&mut s, "(lam (x) (if (lt 0 x) (lam (y) (add y 1)) (lam (y) (add y 1))))");

    let proof = prove_closure_expr(&s, f).expect("a Clo-typed top-level result should now get a closure proof");
    assert_eq!(proof.arity, 1);
    kernel::check_in(&proof.globals, &Ctx::new(), &proof.proof, &kernel::id(proof.result_ty, proof.denotation, proof.denotation))
        .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn a_bare_closure_typed_parameter_read_gets_a_closure_proof() {
    // `f`'s own arity is inferred as 1
    // only because the scan (`shape::scan_for_closure_calls`, depth-aware,
    // `OtherCall` -> `None`) needs *some* use-site call
    // to assign it one at all (see `docs/types.md` section 3.1's own
    // "Default" rule), supplied here by the condition `f 0` (its own
    // value otherwise unused); both branches then read `f` itself as
    // a bare value, exercising `Term::Var(i)`'s own `Denoted::Clo`
    // case as `prove_closure_expr`'s own top-level result -- the
    // simplest possible instance of the new capability.
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (f) (if (f 0) f f))");

    let proof = prove_closure_expr(&s, h).expect("a bare Clo-typed parameter read should get a closure proof");
    assert_eq!(proof.arity, 1);
    kernel::check_in(&proof.globals, &Ctx::new(), &proof.proof, &kernel::id(proof.result_ty, proof.denotation, proof.denotation))
        .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn a_closure_typed_ifs_own_result_used_as_a_value_gets_a_closure_proof() {
    // The If's own result (Denoted::Clo, via
    // the new `ite_clo` postulate) is used as the *argument* of `\g x. g x`
    // (matching its own closure-typed parameter `g`), not as a
    // directly-called combinator's implicit return -- exactly the
    // shape `ite_clo` actually needs to be reachable (see
    // calling_a_literal_lambda_whose_own_body_picks_between_two_closures_is_still_out_of_scope
    // above for the shape that still isn't).
    let mut s = TermStore::new();
    let f = source(&mut s, "(lam (w) ((let (g (if (lt 0 w) (lam (y) (add y 1)) (lam (z) (sub z 1)))) (lam (x) (g x))) 5))");

    let proof = prove_closure_expr(&s, f).expect("an If between two closures used as a value should get a closure proof");
    assert_eq!(proof.arity, 1);
    kernel::check_in(
        &proof.globals,
        &Ctx::new(),
        &proof.proof,
        &kernel::id(proof.result_ty, proof.denotation, proof.denotation),
    )
    .expect("the recorded proof should independently re-typecheck");

    assert!(compile::try_compile(&s, f).is_some());
}

#[test]
fn an_if_mismatching_int_and_clo_branches_is_out_of_scope() {
    // One branch Clo (`inc`), the other Int (`5`) -- neither ite_ref nor ite_clo
    // applies; rejected as a genuine type mismatch, not silently
    // accepted as either.
    let mut s = TermStore::new();
    let f = source(&mut s, "(lam (w) ((let (g (if (lt 0 w) (lam (y) (add y 1)) 5)) (lam (x) (g x))) 5))");

    assert!(prove_closure_expr(&s, f).is_none());
}

#[test]
fn one_closure_terms_proof_is_rejected_against_anothers_type() {
    // Adversarial: twice_inc_5's proof, checked in its own ctx, against
    // twice-alone's type -- must be rejected, not somehow typecheck.
    let mut s = TermStore::new();
    let applied = twice_inc_5(&mut s);
    let applied_proof = prove_closure_expr(&s, applied).expect("(twice inc) 5 should get a closure proof");

    let mut s2 = TermStore::new();
    let t2 = twice(&mut s2);
    let alone_proof = prove_closure_expr(&s2, t2).expect("twice alone should get a closure proof");

    assert!(
        kernel::check_in(
            &applied_proof.globals,
            &Ctx::new(),
            &applied_proof.proof,
            &kernel::id(alone_proof.result_ty, alone_proof.denotation, alone_proof.denotation),
        )
        .is_err(),
        "(twice inc) 5's proof should be rejected against twice-alone's type"
    );
}

// --- over-applied closures, applied to literal arguments -----------------------
//
// Calls whose saturated result is itself a closure (chosen by an `If`, a partial application, or a further call) and is
// then applied to more arguments, with every argument a literal. These are the shapes the deleted per-call witness
// engine (`eval_and_prove`, 2026-10-26 "CU3") had a special case for; `prove_closure_expr` covers each one with no
// shape-specific code, and `prove_closure_expr_instance` declines them (its trace-following inliner handles closures
// reached through a parameter, not a closed over-application). The arithmetic is asymmetric so an argument-order
// mix-up changes the value the interpreter check pins.

/// `h(args)` evaluates to `expected` in the interpreter, and `prove_closure_expr` proves `h` for every input, with a
/// proof that re-checks from scratch.
fn check_closed_closure_proof(s: &TermStore, h: Hash, args: &[i64], expected: i64) {
    assert_eq!(eval::apply_term(s, h, args).unwrap(), expected, "{args:?}: interpreter sanity check");
    let proof = prove_closure_expr(s, h).unwrap_or_else(|| panic!("{args:?}: should get a closure proof"));
    kernel::check_in(&proof.globals, &Ctx::new(), &proof.proof, &kernel::id(proof.result_ty, proof.denotation, proof.denotation))
        .expect("the recorded proof should independently re-typecheck");
}

#[test]
fn an_over_applied_if_between_two_non_symmetric_closures_gets_a_closure_proof() {
    let mut s = TermStore::new();
    for (a_val, c_val, d_val, expected) in [(5, 10, 3, 7), (-5, 10, 3, -7)] {
        let h = source(
            &mut s,
            &format!("((let (a {a_val}) (if (lt 0 a) (lam (c d) (sub c d)) (lam (c d) (sub d c)))) {c_val} {d_val})"),
        );
        check_closed_closure_proof(&s, h, &[], expected);
    }
}

#[test]
fn an_inner_closures_captures_resolve_against_its_roots_own_frame_in_a_closure_proof() {
    // The closures capture `w` from the frame of the `\w.` around the call.
    let mut s = TermStore::new();
    for (w_val, a_val, c_val, expected) in [(100, 10, 5, 115), (100, -10, 5, -115)] {
        let h = source(
            &mut s,
            &format!("(lam (w) ((let (a {a_val}) (if (lt 0 a) (lam (c) (add (add a w) c)) (lam (c) (sub (sub a w) c)))) {c_val}))"),
        );
        check_closed_closure_proof(&s, h, &[w_val], expected);
    }
}

#[test]
fn an_over_applied_partial_application_root_gets_a_closure_proof() {
    let mut s = TermStore::new();
    // Curried, as curry leaves it: `(\x y. ..) a` is `(\x. I (\y. ..)) a`.
    let h = source(&mut s, "((let (a 5) ((let (k (lam (x) (let (k (lam (y) (add (mul x 10) y))) k))) k) a)) 3)");
    check_closed_closure_proof(&s, h, &[], 53);

    // The same through two more levels of saturated calls that each return a closure.
    let h_term = source(&mut s, "((let (r 11) (let (o r) (let (m o) (let (p m) (let (k (lam (q) (sub p q))) k))))) 4)");
    check_closed_closure_proof(&s, h_term, &[], 7);
}

#[test]
fn an_over_applied_partial_application_root_with_two_supplied_args_and_a_capture_gets_a_closure_proof() {
    // The inner lambda captures `y` from the wrapper, so it is only ever built inside it.
    let mut s = TermStore::new();
    let h = source(&mut s, "((let (x 5) (let (k (lam (y) ((let (p x) (let (k (lam (q) (let (k (lam (r) (add (add (add (mul p 100) (mul q 10)) r) y))) k))) k)) y))) k)) 7 3)");
    check_closed_closure_proof(&s, h, &[], 580);
}

#[test]
fn a_closure_reached_only_through_a_further_saturated_call_gets_a_closure_proof() {
    for (a_val, b_val, c_val, expected) in [(5, 3, 7, 37), (-5, 3, 7, 6)] {
        let mut s = TermStore::new();
        let h = source(
            &mut s,
            &format!(
                "((let (a {a_val}) (lam (b) (if (lt 0 a) (let (x b) (let (p x) (lam (q) (add (mul p 10) q)))) (lam (y) (sub y 1))))) {b_val} {c_val})"
            ),
        );
        let (s, h) = pipeline_term(s, h);
        check_closed_closure_proof(&s, h, &[], expected);
    }
}

#[test]
fn a_self_recursive_root_whose_body_never_self_calls_gets_a_closure_proof() {
    // A `Rec`-wrapped root that never self-calls.
    let mut s = TermStore::new();
    for (a_val, c_val, expected) in [(5, 3, 8), (-5, 10, 15)] {
        let h = source(
            &mut s,
            &format!("((rec helper (a) (if (lt 0 a) (lam (c) (add c a)) (lam (c) (sub c a)))) {a_val} {c_val})"),
        );
        check_closed_closure_proof(&s, h, &[], expected);
    }
}

#[test]
fn a_nested_if_choosing_among_three_closures_gets_a_closure_proof() {
    let mut s = TermStore::new();
    for (a_val, c_val, expected) in [(5, 3, 4), (20, 3, 3), (-5, 3, 2)] {
        let h = source(
            &mut s,
            &format!(
                "((let (a {a_val}) (if (lt 0 a) (if (lt 10 a) (lam (c) c) (lam (c) (add c 1))) (lam (c) (sub c 1)))) {c_val})"
            ),
        );
        check_closed_closure_proof(&s, h, &[], expected);
    }
}

// A parameter that only flows out (`\k. k`, the curry's `I`) takes the type of what flows in, and a closure value's
// type is its own arity plus that of the closure its body returns.

#[test]
fn a_closure_returned_through_an_identity_is_typed_by_its_argument() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (w) ((let (k (lam (z) (add z w))) k) 3))");
    check_closed_closure_proof(&s, h, &[5], 8);
}

#[test]
fn a_closure_whose_body_returns_a_closure_has_both_arities() {
    // `\y. (\k. k) (\z. y + z)` is the curry's form of `\y z. y + z`: a `Clo_2` value, called with two arguments.
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (w) (let (g (lam (y) (let (k (lam (z) (add y z))) k))) (g w 2)))");
    check_closed_closure_proof(&s, h, &[5], 7);
}

#[test]
fn a_parameter_used_as_an_int_takes_no_closure_type_from_its_argument() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (w) (add (let (x (lam (z) z)) (add x 1)) w))");
    assert!(prove_closure_expr(&s, h).is_none());
}

#[test]
fn a_curried_closure_over_applied_through_an_if_agrees_with_the_interpreter() {
    // Found by the s3 spike's fuzzing: the curried branches were typed `Clo_1`, the call site `Clo_2`, and
    // composing them panicked in a debug build (`debug_assert_has_type`).
    let mut s = TermStore::new();
    let h = source(
        &mut s,
        "(lam (w v) (add ((let (x w) (if (lt -4 0) (lam (y z) ((let (a 0) (lam (b) ((let (c 1) (lam (d) 0)) 0))) 0)) (lam (y z) 0))) v (sub 0 23)) (let (q (lam (a b) (add a b))) (if (lt 0 1) (q 1 2) (q 1)))))",
    );
    let mut jit = crate::jit::JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[1, 2]), eval::apply_term(&s, h, &[1, 2]));
}

#[test]
fn a_pass_through_parameter_instantiated_as_a_closure_is_declined_when_the_call_type_is_undetermined() {
    // `k` only flows out, so it takes `\z. z`'s `Clo_1`; the `If` then mixes `Clo_1` with `Int`, which leaves the
    // call's type undetermined. That default reads as `Int`, which is only sound while every parameter keeps its own
    // declared type: here the call returns a closure at `w < 0`, so the proof must decline.
    let mut s = TermStore::new();
    let f = source(&mut s, "(lam (w) ((let (c w) (lam (k) (if (lt c 0) k 3))) (lam (z) z)))");

    assert!(prove_closure_expr(&s, f).is_none(), "an undetermined call type over an instantiated parameter must decline, not default to Int");
}

#[test]
fn one_combinator_called_at_two_parameter_types_gets_one_postulate_per_type() {
    // `\k. k` is called once at `Int` and once (over-applied) at `Clo_1`: `call_ref` must key its postulate by the
    // parameter types too, or the second call would reuse the `Int -> Int` one.
    let mut s = TermStore::new();
    let f = source(&mut s, "(lam (w) (add (let (k w) k) ((let (k (lam (z) (add z 1))) k) w)))");

    check_closed_closure_proof(&s, f, &[5], 11);
}

// --- over-applications whose result still has arrows left (spec D4) ------------------------------------------
//
// `(\k. k)` hands back a closure, so the saturated call returns a `Clo_m` and the extra arguments peel only some of its
// arrows. Typing the over-application `Int` made the root's value arity too short and the debug type check panic.

#[test]
fn an_over_application_returning_a_closure_with_arrows_left_gets_a_closure_proof() {
    let mut s = TermStore::new();
    let h = source(
        &mut s,
        "((let (x 5) (let (k (lam (y) ((let (p x) (let (k (lam (q) (let (k (lam (r) (add (add (add (mul p 100) (mul q 10)) r) y))) k))) k)) y))) k)) 7 3)",
    );
    check_closed_closure_proof(&s, h, &[], 580);
}

#[test]
fn an_over_application_returning_a_closure_with_arrows_left_with_a_computed_argument_gets_a_closure_proof() {
    let mut s = TermStore::new();
    let h = source(
        &mut s,
        "((let (x 5) (let (k (lam (y) ((let (p (add x 1)) (let (k (lam (q) (let (k (lam (r) (add (add (add (mul p 100) (mul q 10)) r) y))) k))) k)) y))) k)) 7 3)",
    );
    check_closed_closure_proof(&s, h, &[], 680);
}

#[test]
fn an_over_application_returning_a_closure_with_arrows_left_with_a_capture_gets_a_closure_proof() {
    let mut s = TermStore::new();
    let h = source(
        &mut s,
        "(lam (n) ((let (x 5) (let (k (lam (y) ((let (p x) (let (k (lam (q) (let (k (lam (r) (add (add (add (add (mul p 100) (mul q 10)) r) y) n))) k))) k)) y))) k)) 7 3))",
    );
    check_closed_closure_proof(&s, h, &[1], 581);
}

#[test]
fn an_over_applications_closure_result_used_as_a_value_gets_a_closure_proof() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (n) (let (f ((let (a n) (lam (b) (let (k (lam (c d) (add (add (add a b) c) d))) k))) 1 2)) (f 5)))");
    check_closed_closure_proof(&s, h, &[10], 18);
}

#[test]
fn a_parameter_called_only_through_a_capture_gets_a_closure_proof() {
    // `g` is called only inside the nested `\x.`: the scan follows the capture, so `g` is typed as a closure.
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (y) ((let (g (lam (z) z)) (let (k (lam (x) (g x))) k)) y))");
    check_closed_closure_proof(&s, h, &[4], 4);
}

#[test]
fn a_parameter_called_through_a_capture_at_the_wrong_arity_is_declined() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (y) ((let (g (lam (z) z)) (let (k (lam (x) (g x 1))) k)) y))");
    assert!(prove_closure_expr(&s, h).is_none());
}

#[test]
fn the_prover_declines_a_raw_root_ending_in_a_rec_partial_application() {
    // Called directly on a raw root whose result is a `Rec` partial application, the prover declines: no wrapper
    // slot denotes it (spec D3; the shapes of the `s3-r8-final-attack` run). The JIT reaches the same terms curried.
    let mut s = TermStore::new();
    let r2 = "(rec f (n acc) (if (le n 0) acc (f (sub n 1) (mul n acc))))";
    let r3 = "(rec g (b c d) (if (le b 0) (add c d) (g (sub b 1) (add c 1) d)))";
    let mut shapes = vec![a_pap_of_a_self_recursive_combinator(&mut s), a_pap_of_a_capturing_self_recursive_combinator(&mut s)];
    for src in [
        format!("(let (g ({r2} 3)) (g 1))"),
        format!("(let (g ({r3} 4)) (g 5 6))"),
        format!("(let (g ({r3} 4 5)) (g 6))"),
        format!("(let (g ({r3} 4)) (g 9))"),
        format!("(lam (z) (let (g ({r2} z)) (g 1)))"),
    ] {
        shapes.push(source(&mut s, &src));
    }
    for (i, h) in shapes.into_iter().enumerate() {
        assert!(prove_closure_expr(&s, h).is_none(), "shape {i} should be declined");
    }

    // The saturated one proves.
    let h = source(&mut s, &format!("(let (g {r2}) (g 1 2))"));
    check_closed_closure_proof(&s, h, &[], 2);
}
