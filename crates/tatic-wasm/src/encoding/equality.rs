use super::*;

// ---- The equality test and the bit gates `not_` and `mux` it is built from.

/// `\a C t f. a C f t`: one gate, not `xor a true`.
pub fn not_(x: Expr) -> Expr {
    app(constant(|| lam(bool0(), lam(sort(0), lam(var(0), lam(var(1), app3(var(3), var(2), var(0), var(1))))))), x)
}
/// `\c x y C t f. c C (x C t f) (y C t f)`: one gate, not `or (and c x) (and (not c) y)`.
pub fn mux(c: Expr, x: Expr, y: Expr) -> Expr {
    // ctx [c, x, y, C, t, f]: f=0 t=1 C=2 y=3 x=4 c=5
    let gate = || lam(bool0(), bool2(app3(var(5), var(2), app3(var(4), var(2), var(1), var(0)), app3(var(3), var(2), var(1), var(0)))));
    app3(constant(gate), c, x, y)
}
/// `\a b. a Bool0 (\a_i. b Bool0 (\b_i. and_i xnor(a_i, b_i)))`, closed, of type `Bv_n -> Bv_n -> Bool0`.
pub fn eq_bv(n: usize) -> Expr {
    // ctx [a, b, a_0.., b_0..]: a_i = var(2n-1-i), b_i = var(n-1-i)
    let mut acc = t();
    for i in 0..n {
        acc = and(acc, not_(xor(var((2 * n - 1 - i) as u32), var((n - 1 - i) as u32))));
    }
    for _ in 0..n {
        acc = lam(bool0(), acc);
    }
    let mut inner = app2(var(n as u32), bool0(), acc);
    for _ in 0..n {
        inner = lam(bool0(), inner);
    }
    lam(bv_ty(n), lam(bv_ty(n), app2(var(1), bool0(), inner)))
}
/// Canonical `GoodBv (lit n v)`: `\P step. step bits.. (\P h1 h0. h_bit)..`
pub fn good_lit(n: usize, v: u128) -> Expr {
    let bit_good = |b: bool| lam(arrow(bool0(), sort(1)), lam(app(var(0), t()), lam(app(var(1), f()), var(if b { 1 } else { 0 }))));
    let mut args: Vec<Expr> = (0..n).map(|i| bit((v >> i) & 1 == 1)).collect();
    args.extend((0..n).map(|i| bit_good((v >> i) & 1 == 1)));
    lam(arrow(bv_ty(n), sort(2)), lam(good_bv_step(n), apps(var(0), args)))
}
