use super::*;

#[test]
fn universes_stratify() {
    assert_eq!(typecheck(&sort(0)).unwrap(), sort(1));
    assert_eq!(typecheck(&sort(5)).unwrap(), sort(6));
}

#[test]
fn a_maximal_universe_level_is_a_clean_type_error_not_an_overflow_panic() {
    // Type_{u32::MAX} has no successor sort representable in this
    // encoding -- infer's own `i.checked_add(1)` reports that as an
    // ordinary Err, rather than panicking on the arithmetic overflow
    // `i + 1` would otherwise trigger (checked in debug builds, wrapping
    // silently to Type0 in release -- neither of which is the honest
    // "this term doesn't typecheck" answer every other rejection here
    // gives).
    assert!(typecheck(&sort(u32::MAX)).is_err());
}

#[test]
fn identity_function_typechecks() {
    // \A:Type0. \x:A. x  :  Pi A:Type0. A -> A
    let f = lam(sort(0), lam(var(0), var(0)));
    let ty = typecheck(&f).unwrap();
    let expected = pi(sort(0), arrow(var(0), var(0)));
    assert!(def_eq(&ty, &expected), "got {ty:?}");
}

#[test]
fn refl_typechecks_for_a_postulated_element() {
    let mut p = Postulates::new();
    let a_pos = p.push(sort(0)); // A : Type0
    let a0_pos = p.push(p.get(a_pos)); // a0 : A

    let a0 = p.get(a0_pos);
    let ty = p.infer(&refl(a0)).unwrap();
    assert!(def_eq(&ty, &id(p.get(a_pos), a0, a0)));
}

#[test]
fn a_const_has_its_globals_type() {
    let g = two_globals();
    let a = mk(Node::Const(1));
    assert_eq!(infer_in(&g, &Ctx::new(), &a), Ok(mk(Node::Const(0))));
    assert_eq!(check_in(&g, &Ctx::new(), &refl(a), &id(mk(Node::Const(0)), a, a)), Ok(()));
    // No shift: the same `Const` has the same type under a binder.
    assert_eq!(infer_in(&g, &Ctx::new(), &lam(sort(0), mk(Node::Const(1)))), Ok(pi(sort(0), mk(Node::Const(0)))));
}

#[test]
fn a_const_past_the_environment_is_rejected() {
    assert!(infer_in(&two_globals(), &Ctx::new(), &mk(Node::Const(2))).is_err());
    assert!(infer(&Ctx::new(), &mk(Node::Const(0))).is_err(), "no globals at all");
}

/// `Const(l)` names a global, never a binder the kernel pushed. With one
/// global, `Const(1)` under a binder would be that binder if constants
/// and binders shared one vector, and `(λx:A. Const(1)) a` would then
/// reduce to a `Const(1)` that refers to nothing.
#[test]
fn a_const_at_a_binders_position_is_rejected() {
    let mut g = Globals::new();
    g.push_back(persist(sort(0)));
    assert!(infer_in(&g, &Ctx::new(), &lam(mk(Node::Const(0)), mk(Node::Const(1)))).is_err());
    let mut ctx = Ctx::new();
    ctx.push_back(mk(Node::Const(0)));
    assert!(infer_in(&g, &ctx, &mk(Node::Const(1))).is_err(), "a caller's local isn't a global either");
}

/// A global's type must be closed: no loose `Var` (it would mean a
/// different thing at every depth) and no `Free`.
#[test]
fn a_global_whose_type_is_open_is_rejected() {
    for bad in [var(0), mk(Node::Free(0)), pi(sort(0), var(1))] {
        let mut g = Globals::new();
        g.push_back(persist(bad));
        assert!(infer_in(&g, &Ctx::new(), &mk(Node::Const(0))).is_err(), "{bad:?}");
    }
}

/// A `Free` fails the check wherever it sits, including where `infer`
/// never looks: a lambda's domain under `check` (compared by `def_eq`
/// only) and the expected type, each under a redex that reduces the
/// `Free` away. `infer_in` faces the same trap: `infer` hands an
/// `App`'s argument to `Checker::check`, so a `Free` hidden in that
/// argument's own lambda domain
/// reduces away under `def_eq` and is never itself inferred -- this is
/// the case the final review's counterexample found with the door
/// removed (`docs/related-work/` §67).
#[test]
fn a_free_is_rejected_everywhere() {
    let g = two_globals();
    let none = Ctx::new();
    let hide = |x: Expr| app(lam(mk(Node::Free(0)), x), mk(Node::Const(1))); // reduces to x
    let unhide = |x: Expr| app(lam(mk(Node::Const(0)), x), mk(Node::Const(1)));
    assert!(infer_in(&g, &none, &mk(Node::Free(0))).is_err());
    assert!(infer_in(&g, &none, &lam(sort(0), mk(Node::Free(0)))).is_err(), "under a binder");
    assert!(infer_in(&g, &none, &pi(mk(Node::Free(0)), sort(0))).is_err(), "in a type");
    assert!(check_in(&g, &none, &mk(Node::Const(1)), &hide(mk(Node::Const(0)))).is_err(), "in the expected type");
    let lam_hidden_dom = lam(hide(mk(Node::Const(0))), mk(Node::Const(1)));
    assert!(check_in(&g, &none, &lam_hidden_dom, &pi(mk(Node::Const(0)), mk(Node::Const(0)))).is_err(), "in a checked lambda's domain");
    let mut ctx = Ctx::new();
    ctx.push_back(mk(Node::Free(0)));
    assert!(infer_in(&g, &ctx, &var(0)).is_err(), "in a context entry");

    // `infer_in`, not just `check_in`: an `App`'s argument goes to
    // `Checker::check`, whose `Lam` rule against a `Pi` compares the domain
    // by `def_eq` and never infers it. With the door removed, this
    // exact term type-checked and returned `Ok(Const(0))` -- the
    // hidden `Free` in the argument's lambda domain reduced away
    // under `def_eq` without ever being inferred.
    let arg_hidden_dom = app(
        lam(arrow(mk(Node::Const(0)), mk(Node::Const(0))), mk(Node::Const(1))),
        lam(hide(mk(Node::Const(0))), mk(Node::Const(1))),
    );
    assert!(infer_in(&g, &none, &arg_hidden_dom).is_err(), "in an argument's lambda domain");
    let arg_unhidden_dom = app(
        lam(arrow(mk(Node::Const(0)), mk(Node::Const(0))), mk(Node::Const(1))),
        lam(unhide(mk(Node::Const(0))), mk(Node::Const(1))),
    );
    assert_eq!(infer_in(&g, &none, &arg_unhidden_dom), Ok(mk(Node::Const(0))));

    // The same terms without the `Free` are fine, so the rejections
    // above are the `Free`'s doing.
    assert_eq!(check_in(&g, &none, &mk(Node::Const(1)), &unhide(mk(Node::Const(0)))), Ok(()));
    assert_eq!(check_in(&g, &none, &lam(unhide(mk(Node::Const(0))), mk(Node::Const(1))), &pi(mk(Node::Const(0)), mk(Node::Const(0)))), Ok(()));
}

/// `check_in` checks its claim is a type before checking the proof, as
/// Lean's `check_constant_val` and Coq's `infer_definition` do
/// (docs/related-work/ §67). Without that, a malformed claim is "proved".
#[test]
fn a_claim_that_isnt_a_type_is_rejected() {
    let g = two_globals();
    let none = Ctx::new();
    let a = mk(Node::Const(1)); // a term of type A, not a type
    assert!(check_in(&g, &none, &lam(a, var(0)), &pi(a, a)).is_err(), "Π(x:a). a");
    let ghost = app(lam(mk(Node::Const(99)), mk(Node::Const(0))), a); // reduces to A
    assert!(check_in(&g, &none, &a, &ghost).is_err(), "a claim naming a constant that doesn't exist");
    // Well-formed claims still check.
    assert_eq!(check_in(&g, &none, &lam(mk(Node::Const(0)), var(0)), &pi(mk(Node::Const(0)), mk(Node::Const(0)))), Ok(()));
    assert_eq!(check_in(&g, &none, &a, &app(lam(mk(Node::Const(0)), mk(Node::Const(0))), a)), Ok(()));
}

/// Checking a lambda against a Π infers its annotation to a `Sort`,
/// as `infer` does, rather than only comparing it with the domain:
/// here the claim is well-formed and the annotation reduces to the
/// domain, but names a constant that doesn't exist.
#[test]
fn a_checked_lambdas_annotation_must_be_a_type() {
    let g = two_globals();
    let none = Ctx::new();
    let ghost = app(lam(mk(Node::Const(99)), mk(Node::Const(0))), mk(Node::Const(1))); // reduces to A
    let claim = pi(mk(Node::Const(0)), mk(Node::Const(0)));
    assert!(check_in(&g, &none, &lam(ghost, var(0)), &claim).is_err());
    let fine = app(lam(mk(Node::Const(0)), mk(Node::Const(0))), mk(Node::Const(1)));
    assert_eq!(check_in(&g, &none, &lam(fine, var(0)), &claim), Ok(()));
}
