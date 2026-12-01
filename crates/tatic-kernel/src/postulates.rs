//! Builders over `Globals`: `Postulates` (assumed constants and parameter scopes) and the equality combinators
//! (`sym`, `transport`, `cong1`, ...). Nothing here is read by the checker; a term built with it is checked like any
//! other. A module of the kernel crate, so it keeps access to the private fields of `Globals` and `Ctx`.

use super::*;

/// Builds a context of *postulated* (assumed) constants: pushes a type and
/// returns a handle that can be resolved, at any later point while still
/// building on the same context, to the reference that correctly refers to
/// it. `globals` only grows -- nothing ever truncates it -- so `Const(pos)`
/// is stable regardless of how many more postulates get pushed afterward, or
/// how many builder scopes open and close around it.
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
/// A scope's parameters (`bind`) are `Free(level)`s, which no push shifts.
/// Levels come from a counter that never reuses one, so a `Free` that
/// escapes its scope can't be bound by a later scope's `close` and is
/// rejected by the kernel instead (`docs/related-work/` §70).
///
/// A `push` may happen inside an open scope: it adds a global, which that
/// scope's `close` doesn't wrap. Its type must be closed, so a scope's own
/// entry, whose type mentions a parameter, can't be pushed by mistake;
/// bind it.
#[derive(Clone)]
pub struct Postulates {
    pub globals: Globals,
    /// The live parameters' `Free` levels and types, in increasing level
    /// order. A type may mention earlier parameters as `Free`s.
    pub(super) params: Vec<(u32, PExpr)>,
    /// The next `Free` level `bind` hands out. Never lowered.
    pub(super) next_free: u32,
    /// How many scopes are open.
    pub(super) scopes: u32,
}

/// A builder scope from `Postulates::open` to `close` or `abandon`.
#[must_use]
pub struct Scope {
    /// How many parameters were live (`params.len()`) when this scope
    /// opened: `close`/`abandon` roll `params` back to here.
    params_len: usize,
    /// The first `Free` level this scope can hand out: every level handed
    /// out before this scope opened is below it.
    first: u32,
    /// How many scopes were already open when this one opened
    /// (`Postulates::scopes` before `open` incremented it). `close` and
    /// `abandon` assert only the innermost scope (`self.scopes == depth +
    /// 1`) is closing, so scopes must close innermost-first.
    depth: u32,
}

/// `abstract_frees`' memo for one set of `levels`: a shared node's result
/// by node and depth.
type FreesMemo = HashMap<(Key, u32), Expr>;

/// Under `d` binders of `e`, `Free(levels[j])` becomes the `Var` for the
/// `j`-th of `levels.len()` binders wrapped outside `e`, outermost
/// first. A `Free` not in `levels` (an enclosing scope's, or one that
/// escaped a closed scope) is left for the final check to reject.
///
/// Builder-side, not trusted: the kernel checks what `close` builds. It
/// mirrors `shift`, with `free` in place of `loose` for the skip test,
/// since every level in `levels` is at least `first`.
fn abstract_frees(e: &Expr, first: u32, levels: &[u32], d: u32) -> Expr {
    with_spaces(|s| abstract_frees_in(s, e, first, levels, d, &mut FreesMemo::new()))
}

/// `abstract_frees` with a memo shared across calls for the same
/// `levels`. A node with two or more parents is memoised by node and
/// depth, as `Checker::infer` does, so a shared subterm is walked once and its
/// result stays shared. Unmemoised, a doubling DAG is walked as the tree
/// it unfolds to, and the copy loses the sharing `infer`'s memo relies on
/// (`docs/related-work/` §63).
fn abstract_frees_in(s: &Spaces, e: &Expr, first: u32, levels: &[u32], d: u32, memo: &mut FreesMemo) -> Expr {
    if s.free(e) <= first {
        return *e;
    }
    let mut go = |x: Expr, d: u32| {
        if s.free(&x) <= first {
            return x;
        }
        if !s.shared(&x) {
            return abstract_frees_in(s, &x, first, levels, d, memo);
        }
        let key = (s.key(&x), d);
        if let Some(r) = memo.get(&key) {
            return *r;
        }
        let r = abstract_frees_in(s, &x, first, levels, d, memo);
        memo.insert(key, r);
        r
    };
    grow(|| match s.node(e) {
        Node::Free(l) => match levels.binary_search(&l) {
            Ok(j) => var(d + (levels.len() - 1 - j) as u32),
            Err(_) => *e,
        },
        Node::Var(_) | Node::Sort(_) | Node::Const(_) => *e,
        n => s.mk(n.map_kids(|x, under| go(x, d + under as u32))),
    })
}

/// Which binders `Postulates::close` wraps: `Pi` to build a type that
/// quantifies over the scope's entries, `Lam` for a value of that type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binder {
    Pi,
    Lam,
}

impl Postulates {
    pub fn new() -> Self {
        Postulates { globals: Globals::new(), params: Vec::new(), next_free: 0, scopes: 0 }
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
    /// Opens a builder scope: parameters bound after this point (`bind`)
    /// belong to it until `close` or `abandon`.
    pub fn open(&mut self) -> Scope {
        let s = Scope { params_len: self.params.len(), first: self.next_free, depth: self.scopes };
        self.scopes += 1;
        s
    }
    /// Adds a parameter of type `ty` to the innermost open scope and
    /// returns it as a fresh `Free` level. `ty` may mention the live
    /// parameters, and is checked to be a type. Panics outside a scope.
    pub fn bind(&mut self, ty: Expr) -> Expr {
        assert!(self.scopes > 0, "bind outside a scope");
        if let Err(err) = self.infer_open(&ty).and_then(|t| with_spaces(|s| expect_sort(s, &t)).map(|_| ())) {
            panic!("a parameter's type isn't a type: {err}\n  type: {ty:?}");
        }
        let l = self.next_free;
        self.next_free = l.checked_add(1).expect("Free levels ran out");
        self.params.push((l, persist(ty)));
        mk(Node::Free(l))
    }
    /// Wraps a binder around `body` for each parameter bound since `s` was
    /// opened, outermost first, then rolls them back. A scope that bound
    /// nothing returns `body` unchanged.
    pub fn close(&mut self, s: Scope, binder: Binder, body: Expr) -> Expr {
        assert!(self.scopes == s.depth + 1, "scopes must close innermost-first");
        // A loose `Var` here would be captured by the new binders: it's a
        // sign a scope local escaped `bind`.
        assert!(body.loose() == 0, "close's body has a loose Var: a scope local escaped bind (docs/related-work/ §70)");
        let levels: Vec<u32> = self.params[s.params_len..].iter().map(|(l, _)| *l).collect();
        let mut acc = abstract_frees(&body, s.first, &levels, 0);
        for i in (0..levels.len()).rev() {
            let dom = abstract_frees(&self.params[s.params_len + i].1.get(), s.first, &levels[..i], 0);
            acc = match binder {
                Binder::Pi => pi(dom, acc),
                Binder::Lam => lam(dom, acc),
            };
        }
        self.abandon(s);
        acc
    }
    /// Rolls back what was bound since `s` was opened, closing nothing (for
    /// a build that gave up). `next_free` stays where it is, so no level is
    /// handed out twice (`docs/related-work/` §67).
    pub fn abandon(&mut self, s: Scope) {
        assert!(self.scopes == s.depth + 1, "scopes must close innermost-first");
        self.params.truncate(s.params_len);
        self.scopes = self.scopes.checked_sub(1).expect("scopes underflow");
    }
    pub fn check(&self, e: &Expr, ty: &Expr) -> Result<(), String> {
        check_in(&self.globals, &Ctx::new(), e, ty)
    }
    pub fn infer(&self, e: &Expr) -> Result<Expr, String> {
        infer_in(&self.globals, &Ctx::new(), e)
    }
    /// The globals, a local context of the live parameters' types, and
    /// their levels, for checking a term that mentions them: each
    /// parameter becomes the `Var` for its entry.
    fn open_ctx(&self) -> (Globals, Ctx, Vec<u32>) {
        let levels: Vec<u32> = self.params.iter().map(|(l, _)| *l).collect();
        let locals = self.params.iter().enumerate().map(|(i, (_, ty))| abstract_frees(&ty.get(), 0, &levels[..i], 0)).collect();
        (self.globals.clone(), locals, levels)
    }
    /// `check` for a term and type that may mention the live parameters.
    pub fn check_open(&self, e: &Expr, ty: &Expr) -> Result<(), String> {
        // A loose `Var` would be read as one of the parameters.
        assert!(e.loose() == 0 && ty.loose() == 0, "check_open on a term or type with a loose Var: {e:?} : {ty:?}");
        let (g, l, levels) = self.open_ctx();
        let mut memo = FreesMemo::new();
        let (e, ty) = with_spaces(|s| (abstract_frees_in(s, e, 0, &levels, 0, &mut memo), abstract_frees_in(s, ty, 0, &levels, 0, &mut memo)));
        check_in(&g, &l, &e, &ty)
    }
    /// `infer` for a term that may mention the live parameters. The type
    /// it returns mentions them as `Var`s, not `Free`s, so it's only for
    /// uses like `expect_sort` that don't put it back into a term.
    pub fn infer_open(&self, e: &Expr) -> Result<Expr, String> {
        assert!(e.loose() == 0, "infer_open on a term with a loose Var: {e:?}");
        let (g, l, levels) = self.open_ctx();
        infer_in(&g, &l, &abstract_frees(e, 0, &levels, 0))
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
// The inductive proof of the tail-call-to-loop compilation uses them
// (`cong_n`, in `crates/tatic/src/proof/universal.rs`), so they belong here as
// kernel infrastructure rather than being reinvented ad hoc.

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
