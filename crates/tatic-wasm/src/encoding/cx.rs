//! The binder depth while a term is built, so terms are written with names (`At`), not de Bruijn indices; also the closed check (`holds`) and its panicking forms (`ck`, `checked`).
use super::*;

/// A term together with the binder depth it was built at, so it can be used under more binders (`Cx::at` shifts it).
#[derive(Clone, Copy)]
pub struct At(Expr, u32);

/// The binders around a term while it is built: each one's type, built at the depth before it, outermost first.
/// Binders give their variable as an `At`, so terms are written with names, not indices; the types are for `lift`.
#[derive(Default)]
pub struct Cx(Vec<Expr>);

impl Cx {
    /// The binder depth now: with a term, a key for "this term at this depth" (`machine/sim.rs`'s `conts`).
    pub fn depth(&self) -> u32 {
        self.0.len() as u32
    }
    pub fn at(&self, a: At) -> Expr {
        let d = self.depth().checked_sub(a.1).expect("an At used below its birth depth");
        shift(&a.0, 0, d as i32)
    }
    /// `e`, built at the current depth.
    pub fn mark(&self, e: Expr) -> At {
        At(e, self.depth())
    }
    /// `body` under one more binder of type `ty` (built at the current depth), with that binder's variable, and no
    /// binder emitted (the caller wraps the result).
    pub fn under<R>(&mut self, ty: Expr, body: impl FnOnce(&mut Cx, At) -> R) -> R {
        self.0.push(ty);
        let x = At(var(0), self.depth());
        let b = body(self, x);
        self.0.pop();
        b
    }
    pub fn lam(&mut self, ty: Expr, body: impl FnOnce(&mut Cx, At) -> Expr) -> Expr {
        lam(ty, self.under(ty, body))
    }
    pub fn pi(&mut self, ty: Expr, body: impl FnOnce(&mut Cx, At) -> Expr) -> Expr {
        pi(ty, self.under(ty, body))
    }
    /// `e` (built here) lambda-lifted over the variables it uses: `K u_1 .. u_m` with `K = \x_1:T_1 .. x_m:T_m.
    /// e[u_i := x_i]`, `u_1` outermost, and `e` itself when it is closed. `K`'s body has no variable outside `K`, so a
    /// shift of the result copies only the `T_j` and the `u_i`, not `e`: each `T_j` is `u_j`'s type with the earlier
    /// `u_i` renamed to `x_i` and every other variable left pointing outside.
    pub fn lift(&self, e: Expr) -> Expr {
        let (d, l) = (self.depth(), e.loose());
        if l == 0 {
            return e;
        }
        assert!(l <= d, "a term with a variable outside its Cx");
        let used: Vec<u32> = (0..l).rev().filter(|&k| tatic_kernel::mentions(&e, k)).collect();
        // `t` (at depth d) under the first `jb` of K's binders, those of the used variables that come first: its
        // variables from `l` up move past those binders, and each `k < l` becomes its binder or moves past them too
        let rename = |t: Expr, jb: u32| -> Expr {
            let t = shift(&t, l, (jb + l) as i32);
            let args: Vec<Expr> = (0..l)
                .rev()
                .map(|k| match used[..jb as usize].iter().position(|&u| u == k) {
                    Some(i) => var(jb - 1 - i as u32),
                    None => var(k + jb),
                })
                .collect();
            tatic_kernel::instantiate_all(&t, &args)
        };
        let tys: Vec<Expr> = used.iter().enumerate().map(|(j, &u)| rename(shift(&self.0[(d - 1 - u) as usize], 0, u as i32 + 1), j as u32)).collect();
        let k = tys.into_iter().rev().fold(rename(e, used.len() as u32), |k, t| lam(t, k));
        apps(k, used.iter().map(|&u| var(u)).collect())
    }
}

/// A telescope entry: a binder's type from the variables bound before it.
pub type Ty<'a> = Box<dyn Fn(&mut Cx, &[At]) -> Expr + 'a>;

/// `body` under the telescope `tys`, each binder's type built once and wrapped around the inside by `wrap`: `lam` or `pi`
/// for one side, both at once for a law (`law`).
pub fn tele<R>(c: &mut Cx, tys: &[Ty], xs: &mut Vec<At>, wrap: &dyn Fn(Expr, R) -> R, body: &mut dyn FnMut(&mut Cx, &[At]) -> R) -> R {
    if xs.len() == tys.len() {
        return body(c, xs);
    }
    let ty = tys[xs.len()](c, xs);
    let inner = c.under(ty, |c, x| {
        xs.push(x);
        let b = tele(c, tys, xs, wrap, body);
        xs.pop();
        b
    });
    wrap(ty, inner)
}

/// `(proof, statement)` from one walk of the telescope: `body` gives both at the same depth, so a subterm they share (the
/// `refl` side of an equation) is built once. The proof gets the lambdas, the statement the Pis.
pub fn law(tys: &[Ty], mut body: impl FnMut(&mut Cx, &[At]) -> (Expr, Expr)) -> (Expr, Expr) {
    tele(&mut Cx::default(), tys, &mut vec![], &|ty, (p, s)| (lam(ty, p), pi(ty, s)), &mut body)
}

/// Whether the closed `e : ty` (`Lemmas::holds` for a term over a job's lemma parameters).
pub fn holds(e: &Expr, ty: &Expr) -> Result<(), String> {
    check(&Ctx::new(), e, ty)
}
/// `holds`, panicking with `name` when it fails.
pub fn ck(name: &str, e: &Expr, ty: &Expr) {
    checked(name, holds(e, ty))
}
/// Panics with `name` and the start of the error when a check failed.
pub fn checked(name: &str, r: Result<(), String>) {
    if let Err(m) = r {
        panic!("{name}: {}", m.chars().take(400).collect::<String>());
    }
}

#[macro_export]
macro_rules! ty {
    (|$c:ident, $x:ident| $e:expr) => {
        Box::new(move |$c: &mut $crate::encoding::Cx, $x: &[$crate::encoding::At]| $e) as $crate::encoding::Ty
    };
}
pub use crate::ty;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn under_binds_a_variable_with_no_lambda() {
        let mut cx = Cx::default();
        assert!(cx.under(bool0(), |cx, x| cx.at(x)) == var(0));
        let s = sigma(bool0(), Cx::default().under(bool0(), |cx, x| id(bool0(), cx.at(x), t())));
        assert!(tatic_kernel::typecheck(&s).is_ok());
    }
    /// Under `A : Type0, x : A, b : Bool, y : A`, `Id(A, x, y)` lifts to `K A x y`, `K` closed and over the three
    /// variables it uses (not `b`), with `y`'s type renamed to `K`'s `A`; the lifted telescope checks and is equal to
    /// the original.
    #[test]
    fn lift_closes_over_the_used_variables_only() {
        let build = |lifted: bool| {
            Cx::default().lam(sort(0), |c, a| {
                let ta = c.at(a);
                c.lam(ta, |c, x| {
                    c.lam(bool0(), |c, _b| {
                        let ta = c.at(a);
                        c.lam(ta, |c, y| {
                            let e = id(c.at(a), c.at(x), c.at(y));
                            if lifted { c.lift(e) } else { e }
                        })
                    })
                })
            })
        };
        let (plain, lifted) = (build(false), build(true));
        let body = (0..4).fold(lifted, |e, _| match e.node() { Node::Lam(_, b) => b, _ => panic!("a lambda") });
        let mut args = vec![];
        let mut k = body;
        while let Node::App(f, x) = k.node() {
            args.push(x);
            k = f;
        }
        assert!(k.loose() == 0 && args == vec![var(0), var(2), var(3)], "K closed, applied to A x y");
        let k_ty = |i: usize| (0..i).fold(k, |e, _| match e.node() { Node::Lam(_, b) => b, _ => panic!() });
        assert!(matches!(k_ty(2).node(), Node::Lam(t, _) if t == var(1)), "y's type is K's own A");
        assert!(tatic_kernel::typecheck(&lifted).is_ok());
        assert!(tatic_kernel::def_eq(&lifted, &plain));
        let closed = Cx::default().lam(sort(0), |c, _| c.lift(sort(0)));
        assert!(closed == lam(sort(0), sort(0)), "a closed term is left as it is");
    }
    /// Under `W : Type0, A : Type0, u : W, x : A, y : Id(W, u, u)`, `\_:Id(A, x, x). refl(y)` lifts over `A x y` only,
    /// and `y`'s type keeps pointing outside `K`: at `u` (unused, inside the term's range) and at `W` (outside it).
    #[test]
    fn a_lifted_binder_type_points_outside_at_the_unused_variables() {
        let build = |lifted: bool| {
            Cx::default().lam(sort(0), |c, w| {
                c.lam(sort(0), |c, a| {
                    let tw = c.at(w);
                    c.lam(tw, |c, u| {
                        let ta = c.at(a);
                        c.lam(ta, |c, x| {
                            let ty = id(c.at(w), c.at(u), c.at(u));
                            c.lam(ty, |c, y| {
                                let e = lam(id(c.at(a), c.at(x), c.at(x)), refl(shift(&c.at(y), 0, 1)));
                                if lifted { c.lift(e) } else { e }
                            })
                        })
                    })
                })
            })
        };
        let (plain, lifted) = (build(false), build(true));
        let body = (0..5).fold(lifted, |e, _| match e.node() { Node::Lam(_, b) => b, _ => panic!("a lambda") });
        let (mut args, mut k) = (vec![], body);
        while let Node::App(f, x) = k.node() {
            args.push(x);
            k = f;
        }
        assert!(args == vec![var(0), var(1), var(3)], "K applied to A x y, not u");
        let k_ty = |i: usize| (0..i).fold(k, |e, _| match e.node() { Node::Lam(_, b) => b, _ => panic!() });
        assert!(matches!(k_ty(1).node(), Node::Lam(t, _) if t == var(0)), "x's type is K's own A");
        assert!(matches!(k_ty(2).node(), Node::Lam(t, _) if t == id(var(6), var(4), var(4))), "y's type is W and u, outside K");
        assert!(tatic_kernel::typecheck(&lifted).is_ok());
        assert!(tatic_kernel::def_eq(&lifted, &plain));
    }
    #[test]
    #[should_panic(expected = "below its birth depth")]
    fn an_at_used_below_its_birth_depth_panics() {
        let mut cx = Cx::default();
        let mut leaked = None;
        cx.lam(bool0(), |_, x| { leaked = Some(x); t() });
        cx.at(leaked.unwrap());
    }
    #[test]
    fn a_law_is_its_two_one_sided_telescopes() {
        let tys = [ty!(|_c, _x| bool0()), ty!(|c, x| id(bool0(), c.at(x[0]), c.at(x[0])))];
        let stmt = |c: &mut Cx, x: &[At]| id(bool0(), c.at(x[0]), c.at(x[0]));
        let proof = |c: &mut Cx, x: &[At]| refl(c.at(x[0]));
        let (p, s) = law(&tys, |c, x| (proof(c, x), stmt(c, x)));
        assert!(s == tele(&mut Cx::default(), &tys, &mut vec![], &pi, &mut |c, x| stmt(c, x)));
        assert!(p == tele(&mut Cx::default(), &tys, &mut vec![], &lam, &mut |c, x| proof(c, x)));
        assert!(holds(&p, &s).is_ok());
    }
}
