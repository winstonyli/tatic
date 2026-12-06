//! Builders over `Globals`: `Postulates` (assumed constants and proved theorems) and the equality combinators
//! (`sym`, `transport`, `cong1`, ...). Nothing here is read by the checker; a term built with it is checked like any
//! other. A module of the kernel crate, so it keeps access to the private fields of `Globals` and `Ctx`.

use super::*;

/// Builds a context of *postulated* (assumed) constants: pushes a type and
/// returns a handle that can be resolved, at any later point while still
/// building on the same context, to the reference that correctly refers to
/// it. `globals` only grows -- nothing ever truncates it -- so `Const(pos)`
/// is stable regardless of how many more postulates get pushed afterward.
///
/// Used instead of deriving base types like Bool/Nat/Int. Built from `Pi`
/// alone a "vacuous eliminator" for an empty case needs a witness-extractor
/// shaped like `Pi x : Sort(m). x`, which only exists at `Sort(m+1)`, one
/// universe above what it can extract into.
/// Real kernels take a small base type as primitive; here it is postulated.
///
/// A postulate is referred to by `Const(level)` and checked as one of the
/// kernel's `Globals` (`docs/related-work/` §69).
///
/// A `push`'s type must be closed.
#[derive(Clone)]
pub struct Postulates {
    pub globals: Globals,
}

impl Postulates {
    pub fn new() -> Self {
        Postulates { globals: Globals::new() }
    }
    pub fn push(&mut self, ty: Expr) -> usize {
        let pos = self.globals.len();
        assert!(ty.loose() == 0 && ty.free() == 0, "a postulate's type must be closed: {ty:?}");
        // docs/related-work/ §68: an ill-formed entry sat in the context unchecked
        // until a claim that used it failed. This also catches a postulate
        // referencing itself or a later one: `infer` checks it against
        // `self.globals` as it stands before this push, so a forward
        // `Const` fails in `const_type` with "unknown constant".
        if let Err(err) = self.infer(&ty).and_then(|t| with_spaces(|s| expect_sort(s, &t)).map(|_| ())) {
            panic!("a postulate's type isn't a type: {err}\n  type: {ty:?}");
        }
        self.globals.push_back(persist(ty));
        pos
    }
    /// Adds a theorem: `proof` is checked against `ty` under the globals as they stand, then `ty` is pushed as an entry
    /// and its position returned (`get` it as a `Const`). Both must be closed, so a theorem cites only earlier entries,
    /// never a scope's parameter; an entry means what its own builder checked, so a diverged clone cannot reuse it.
    /// `Err` (nothing pushed) when the proof does not check.
    pub fn prove(&mut self, ty: Expr, proof: Expr) -> Result<usize, String> {
        if ty.loose() != 0 || ty.free() != 0 || proof.loose() != 0 || proof.free() != 0 {
            return Err("a theorem's statement and proof must be closed".into());
        }
        self.check(&proof, &ty)?;
        Ok(self.push(ty))
    }
    pub fn get(&self, pos: usize) -> Expr {
        mk(Node::Const(pos as u32))
    }
    pub fn check(&self, e: &Expr, ty: &Expr) -> Result<(), String> {
        check_in(&self.globals, &Ctx::new(), e, ty)
    }
    pub fn infer(&self, e: &Expr) -> Result<Expr, String> {
        infer_in(&self.globals, &Ctx::new(), e)
    }
}
impl Default for Postulates {
    fn default() -> Self {
        Self::new()
    }
}

// --- reusable proof-term builders ---------------------------------------
//
// Generic lemmas, built once via `J`, for composing equality proofs.
// The inductive proof of the tail-call-to-loop compilation used them
// (`cong_n`), so they belong here as kernel infrastructure rather than being
// reinvented ad hoc.

/// `sym a_ty x y p : Id(A, y, x)`, given `p : Id(A, x, y)` -- propositional
/// symmetry of equality.
pub fn sym(a_ty: &Expr, x: &Expr, y: &Expr, p: Expr) -> Expr {
    // motive(x', y', _) := Id(A, y', x')
    let motive = lam(
        *a_ty,
        lam(
            shift(a_ty, 0, 1),
            lam(
                id(shift(a_ty, 0, 2), var(1), var(0)),
                id(shift(a_ty, 0, 3), var(1), var(2)),
            ),
        ),
    );
    let base = lam(*a_ty, refl(var(0)));
    jelim(motive, base, *x, *y, p)
}

/// `transport sort_k a_ty b_ty p x : b_ty`, given `p : Id(Sort(sort_k),
/// a_ty, b_ty)` and `x : a_ty` -- moves an element from one type to a
/// propositionally equal one (`a_ty`/`b_ty` themselves, as *elements* of
/// `Sort(sort_k)`), the standard operation `J` derives (sometimes called
/// `subst`). Built via `J`'s motive `\A B:Sort(k). \_:Id(Sort(k),A,B). A ->
/// B`, whose base case (`p` a `Refl`) is the identity function.
pub fn transport(sort_k: u32, a_ty: Expr, b_ty: Expr, p: Expr, x: Expr) -> Expr {
    let motive = lam(
        sort(sort_k),
        lam(
            sort(sort_k),
            lam(id(sort(sort_k), var(1), var(0)), arrow(var(2), var(1))),
        ),
    );
    let base = lam(sort(sort_k), lam(var(0), var(0)));
    app(jelim(motive, base, a_ty, b_ty, p), x)
}

/// `cong1 f a b p : Id(B, f a, f b)`, given `p : Id(A, a, b)` and `f : A ->
/// B`. Congruence for a unary function -- applying the same function to
/// equal arguments gives equal results, regardless of what `f` itself
/// computes. `b_ty` is `f`'s codomain, independent of `a_ty` (its domain);
/// callers where `f : A -> A` may pass the same `Expr` for both.
pub fn cong1(a_ty: &Expr, b_ty: &Expr, f: &Expr, a: Expr, b: Expr, p: Expr) -> Expr {
    // Shifted copies are shared through the interning table's shift memo (a scope of their own
    // outside one).
    scoped(|| {
        // motive(a', b', _) := Id(B, f a', f b')
        let motive = lam(
            *a_ty,
            lam(
                shift(a_ty, 0, 1),
                lam(
                    id(shift(a_ty, 0, 2), var(1), var(0)),
                    id(
                        shift(b_ty, 0, 3),
                        app(shift(f, 0, 3), var(2)),
                        app(shift(f, 0, 3), var(1)),
                    ),
                ),
            ),
        );
        let base = lam(*a_ty, refl(app(shift(f, 0, 1), var(0))));
        jelim(motive, base, a, b, p)
    })
}

/// `trans a_ty x y z p1 p2 : Id(A, x, z)`, given `p1 : Id(A,x,y)` and
/// `p2 : Id(A,y,z)`. `a_ty`/`x` must be valid in the same context as
/// `p1`/`p2` (they are held fixed while eliminating on `p2`).
pub fn trans_proof(a_ty: &Expr, x: &Expr, y: &Expr, z: &Expr, p1: Expr, p2: Expr) -> Expr {
    // As in `cong1`.
    scoped(|| {
        // motive(y', z', _) := Id(A, x, y') -> Id(A, x, z')
        let motive = lam(
            *a_ty,
            lam(
                shift(a_ty, 0, 1),
                lam(
                    id(shift(a_ty, 0, 2), shift(x, 0, 2), var(1)),
                    arrow(
                        id(shift(a_ty, 0, 3), shift(x, 0, 3), var(2)),
                        id(shift(a_ty, 0, 3), shift(x, 0, 3), var(1)),
                    ),
                ),
            ),
        );
        let base = lam(
            *a_ty,
            lam(id(shift(a_ty, 0, 1), shift(x, 0, 1), var(0)), var(0)),
        );
        app(jelim(motive, base, *y, *z, p2), p1)
    })
}

/// `cong_n a_ty b_ty f xs ys ps : Id(B, f x_0 .. x_{n-1}, f y_0 .. y_{n-1})`,
/// given `ps[i] : Id(A, xs[i], ys[i])` for each `i` -- congruence for a
/// function of `n` arguments (all of type `A`, result type `B`), built by
/// rewriting one argument at a time (`cong1` on the partial application
/// with that argument's position held open as a fresh binder) and chaining
/// the `n` resulting steps with `trans_proof`. `n == 1` reduces to `cong1`
/// itself (up to an eta-expansion `cong1` doesn't need); `n == 0` is `refl`.
pub fn cong_n(a_ty: &Expr, b_ty: &Expr, f: &Expr, xs: &[Expr], ys: &[Expr], ps: Vec<Expr>) -> Expr {
    assert_eq!(xs.len(), ys.len());
    assert_eq!(xs.len(), ps.len());
    // As in `cong1`; one scope for all the steps, so they share each other's shifted copies.
    scoped(|| {
        let apply = |args: &[Expr]| -> Expr { args.iter().cloned().fold(*f, app) };
        let lhs_all = apply(xs);
        if xs.is_empty() {
            return refl(lhs_all);
        }

        let mut cur_args: Vec<Expr> = xs.to_vec();
        let mut acc: Option<(Expr, Expr)> = None; // (running proof, its right-hand value)
        for i in 0..xs.len() {
            // g := \z. f cur_args[0] .. cur_args[i-1] z cur_args[i+1] ..,
            // built fresh under one new binder, so every other (already-fixed)
            // argument needs reindexing by the binder `g` itself introduces.
            let g_body = cur_args.iter().enumerate().fold(shift(f, 0, 1), |acc, (j, a)| {
                app(acc, if j == i { var(0) } else { shift(a, 0, 1) })
            });
            let g = lam(*a_ty, g_body);
            // `g` is `f` with every position but `i` already filled in -- a
            // *full* application under one open binder, not a curried partial
            // one, so its codomain is `f`'s own full result type `b_ty`
            // regardless of `i`.
            let step = cong1(a_ty, b_ty, &g, cur_args[i], ys[i], ps[i]);
            cur_args[i] = ys[i];
            let after = apply(&cur_args);
            acc = Some(match acc {
                None => (step, after),
                Some((prev, mid)) => (trans_proof(b_ty, &lhs_all, &mid, &after, prev, step), after),
            });
        }
        acc.unwrap().0
    })
}
