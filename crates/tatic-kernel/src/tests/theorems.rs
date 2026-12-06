use super::*;

/// A base of `A : Sort 0` and two distinct postulates `a b : A`.
fn base() -> (Postulates, Expr, Expr, Expr) {
    let mut p = Postulates::new();
    let ty = p.push(sort(0));
    let ty = p.get(ty);
    let (a, b) = (p.push(ty), p.push(ty));
    let (a, b) = (p.get(a), p.get(b));
    (p, ty, a, b)
}

/// A theorem is a `Const` of the statement its proof was checked against, and a later term uses it as one.
#[test]
fn a_theorem_is_a_const_of_its_checked_statement() {
    let (mut p, ty, a, _) = base();
    let st = id(ty, a, a);
    let t = p.prove(st, refl(a)).unwrap();
    assert_eq!(t, 3);
    assert!(p.check(&p.get(t), &st).is_ok());
    // a later law cites it: sym of the theorem has the (same) statement
    assert!(p.check(&sym(&ty, &a, &a, p.get(t)), &st).is_ok());
}

/// A proof that does not check against the statement is refused, and nothing is added.
#[test]
fn a_wrong_proof_is_refused_and_adds_nothing() {
    let (mut p, ty, a, b) = base();
    assert!(p.prove(id(ty, a, b), refl(a)).is_err());
    assert_eq!(p.globals.len(), 3);
}

/// A proof may cite only entries before it: a `Const` at or past its own position is unknown.
#[test]
fn a_proof_may_not_cite_itself_or_a_later_entry() {
    let (mut p, ty, a, _) = base();
    assert!(p.prove(id(ty, a, a), mk(Node::Const(3))).is_err());
    assert!(p.prove(id(ty, a, a), mk(Node::Const(4))).is_err());
    assert_eq!(p.globals.len(), 3);
}

/// A theorem is closed: a statement or proof with a loose variable is refused, and nothing is added.
#[test]
fn a_loose_statement_or_proof_is_refused() {
    let (mut p, ty, a, _) = base();
    assert!(p.prove(id(ty, var(0), var(0)), refl(a)).is_err());
    assert!(p.prove(id(ty, a, a), var(0)).is_err());
    assert_eq!(p.globals.len(), 3);
}

/// Two builders that share a prefix and then diverge each read a `Const` as their own entry: a theorem proved in one
/// gives nothing in the other, where the same position holds a different statement.
#[test]
fn a_theorem_does_not_carry_to_a_diverged_builder() {
    let (mut g1, ty, a, b) = base();
    let mut g2 = g1.clone();
    let t1 = g1.prove(id(ty, a, a), refl(a)).unwrap();
    let t2 = g2.prove(id(ty, b, b), refl(b)).unwrap();
    assert_eq!(t1, t2);
    let c = g1.get(t1);
    assert!(g1.check(&c, &id(ty, a, a)).is_ok());
    assert!(g2.check(&c, &id(ty, a, a)).is_err(), "g2's entry at that position is b = b");
    // nor can a postulate in g2 at a theorem's position in g1 pass for it
    let mut g3 = base().0;
    let ax = g3.push(id(ty, a, b));
    assert!(g1.check(&g1.get(ax), &id(ty, a, b)).is_err());
}

#[test]
#[should_panic(expected = "isn't a type")]
fn push_rejects_an_entry_that_isnt_a_type() {
    let mut p = Postulates::new();
    let a = p.push(sort(0));
    let x = p.push(p.get(a));
    p.push(p.get(x)); // x : A is an element, not a type
}

#[test]
#[should_panic(expected = "closed")]
fn push_rejects_a_postulate_with_a_loose_var() {
    let mut p = Postulates::new();
    p.push(sort(0));
    p.push(var(0));
}

#[test]
#[should_panic(expected = "unknown constant")]
fn push_rejects_a_forward_const() {
    let mut p = Postulates::new();
    p.push(sort(0));
    p.push(mk(Node::Const(1))); // its own level
}
