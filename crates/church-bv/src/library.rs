//! church-bv's proof library over tatic-wasm's `encoding`: good witnesses, case-tree lemmas, truth tables, the gate trait, the laws of `add`; only church-bv calls it, so its dead code is flagged.
use super::*;

// ---- Universal lemma over a symbolic n-bit tuple: `add x zero = x` for `x` with a `GoodBv` witness.

/// GoodBool a := Pi P:(Bool -> Sort1). P true -> P false -> P a   (ctx [a])
pub fn good_bool() -> Expr {
    constant(|| lam(bool0(), pi(arrow(bool0(), sort(1)), pi(app(var(0), t()), pi(app(var(1), f()), app(var(2), var(3)))))))
}
/// `\a g. g motive at_true at_false`, with its type; `motive_body` is written at ctx [b].
pub fn bit_lemma(motive_body: Expr, at_true: Expr, at_false: Expr) -> (Expr, Expr) {
    let motive = lam(bool0(), motive_body);
    let proof = lam(bool0(), lam(app(good_bool(), var(0)), app3(var(0), motive, at_true, at_false)));
    let ty = pi(bool0(), arrow(app(good_bool(), var(0)), motive_body));
    (proof, ty)
}
/// `\C t f. x C t f`, the eta-expansion of the bit `x`, which conversion does not identify with `x`.
pub fn eta_bit(x: &Expr) -> Expr {
    lam(sort(0), lam(var(0), lam(var(1), app3(shift(x, 0, 3), var(2), var(1), var(0)))))
}
/// `Pi x:Bool0. GoodBool x -> Id(x, eta x)`, by cases on the witness: closes an eta gap bit by bit.
pub fn eta_lemma() -> (Expr, Expr) {
    bit_lemma(id(bool0(), var(0), eta_bit(&var(0))), refl(t()), refl(f()))
}
pub fn church_tuple(args: &[Expr]) -> Expr {
    let n = args.len();
    lam(sort(1), lam(karrow(n), apps(var(0), args.iter().map(|a| shift(a, 0, 2)).collect())))
}
/// The hypothesis type of `GoodBv`, placed with `P` as the innermost outer binder:
/// `Pi a_0..a_(n-1). GoodBool a_0 -> .. -> GoodBool a_(n-1) -> P (mk a_0 .. a_(n-1))`.
pub fn good_bv_step(n: usize) -> Expr {
    // at ctx [.. P a_0..a_(n-1) ga_0..ga_(n-1)]: P = var(2n), a_i = var(2n-1-i)
    let args: Vec<Expr> = (0..n).map(|i| var((2 * n - 1 - i) as u32)).collect();
    let mut body = app(var(2 * n as u32), church_tuple(&args));
    for _ in 0..n {
        body = pi(app(good_bool(), var(n as u32 - 1)), body);
    }
    for _ in 0..n {
        body = pi(bool0(), body);
    }
    body
}
/// GoodBv x := Pi P:(Bv_n -> Sort2). (step) -> P x   (ctx [x])
pub fn good_bv(n: usize) -> Expr {
    lam(bv_ty(n), pi(arrow(bv_ty(n), sort(2)), pi(good_bv_step(n), app(var(1), var(2)))))
}

/// Canonical `GoodBv (lit n v)`: `\P step. step bits.. (\P h1 h0. h_bit)..`
pub fn good_lit(n: usize, v: u128) -> Expr {
    let bit_good = |b: bool| lam(arrow(bool0(), sort(1)), lam(app(var(0), t()), lam(app(var(1), f()), var(if b { 1 } else { 0 }))));
    let mut args: Vec<Expr> = (0..n).map(|i| bit((v >> i) & 1 == 1)).collect();
    args.extend((0..n).map(|i| bit_good((v >> i) & 1 == 1)));
    lam(arrow(bv_ty(n), sort(2)), lam(good_bv_step(n), apps(var(0), args)))
}

/// Wraps `body` in the `2n` binders every n-bit law proof opens with: `n` Bool binders, then `n` `good_bool` hypotheses on them.
pub fn binders(n: usize, mut body: Expr) -> Expr {
    for _ in 0..n {
        body = lam(app(good_bool(), var(n as u32 - 1)), body);
    }
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    body
}
/// `\b_0..b_(n-1). \C k. k b_0 .. b_(n-1)`: the vector built from `n` bits (context `[b.., C, k]`: `k` = var 0, `b_i` = var(n+1-i)).
pub fn bits_to_bv(n: usize) -> Expr {
    let mut f = apps(var(0), (0..n).map(|i| var((n + 1 - i) as u32)).collect());
    f = lam(sort(1), lam(karrow(n), f));
    for _ in 0..n {
        f = lam(bool0(), f);
    }
    f
}

// ---- `GoodBool` of a literal bit.

/// `GoodBool` of a literal bit: `\P h1 h0. h_b`.
pub fn good_bit(b: bool) -> Expr {
    lam(arrow(bool0(), sort(1)), lam(app(var(0), t()), lam(app(var(1), f()), var(if b { 1 } else { 0 }))))
}

// ---- `GoodBv` is preserved by the gates and by `add`, `sub` and `lt_word` (design doc section 87).

/// `Pi c y. Good c -> Good y -> Good (op c y)` for a binary bit operation with truth table `tab`, by
/// eliminating both witnesses into the caller's own motive `P` (Good is Sort2).
pub fn good2(op: &dyn Fn(Expr, Expr) -> Expr, tab: &dyn Fn(bool, bool) -> bool) -> (Expr, Expr) {
    // ctx [c, y, gc, gy, P, h1, h0]; `hv` picks the leaf for a truth value
    let hv = |v: bool| if v { var(1) } else { var(0) };
    let motive = lam(bool0(), app(var(3), op(var(0), var(6))));
    let branch = |c: bool| {
        // under the `y'` binder: P = var 3
        let m = lam(bool0(), app(var(3), op(bit(c), var(0))));
        app3(var(3), m, hv(tab(c, true)), hv(tab(c, false)))
    };
    let body = app3(var(4), motive, branch(true), branch(false));
    let proof = lam(bool0(), lam(bool0(), lam(app(good_bool(), var(1)), lam(app(good_bool(), var(1)),
        lam(arrow(bool0(), sort(1)), lam(app(var(0), t()), lam(app(var(1), f()), body)))))));
    let ty = pi(bool0(), pi(bool0(), pi(app(good_bool(), var(1)), pi(app(good_bool(), var(1)),
        app(good_bool(), op(var(3), var(2)))))));
    (proof, ty)
}

/// `good2`'s proof for the gate of a truth table (`gate_circuit`), built once per generation.
pub fn gate_witness(truth: u8) -> Expr {
    constant_n(|tt| good2(&|a, b| gate_app(tt as u8, a, b), &|a, b| truth_bit(tt as u8, a, b)).0, truth as usize)
}

/// `(proof, type)` of `Pi x y. GoodBv x -> GoodBv y -> GoodBv (add x y)`.
pub fn good_add(n: usize) -> (Expr, Expr) {
    good_ripple(n, false)
}
/// `(proof, type)` of `Pi x y. GoodBv x -> GoodBv y -> GoodBv (sub x y)`.
pub fn good_sub(n: usize) -> (Expr, Expr) {
    good_ripple(n, true)
}
pub fn good_ripple(n: usize, sub: bool) -> (Expr, Expr) {
    let [g_and, g_or, g_xor] = [AND_TRUTH, OR_TRUTH, XOR_TRUTH].map(gate_witness);
    good_vec(n, if sub { self::sub(n) } else { add(n) }, &move |a, b, ga, gb| {
        let mut c = f();
        let mut gc = good_bit(false);
        let (mut s, mut gs) = (vec![], vec![]);
        for i in 0..n {
            let x = xor(a[i], b[i]);
            let gx = apps(g_xor, vec![a[i], b[i], ga[i], gb[i]]);
            s.push(xor(x, c));
            gs.push(apps(g_xor, vec![x, c, gx, gc]));
            // the carry's operands: (a, b, x) for add; (~a, b, ~a ^ b) for the borrow
            let (p, gp) = if sub {
                (xor(a[i], t()), apps(g_xor, vec![a[i], t(), ga[i], good_bit(true)]))
            } else {
                (a[i], ga[i])
            };
            let (y, gy) = (b[i], gb[i]);
            let (x2, gx2) = if sub { (xor(p, y), apps(g_xor, vec![p, y, gp, gy])) } else { (x, gx) };
            let ab = and(p, y);
            let g_ab = apps(g_and, vec![p, y, gp, gy]);
            let cx = and(c, x2);
            let g_cx = apps(g_and, vec![c, x2, gc, gx2]);
            let nc = or(ab, cx);
            gc = apps(g_or, vec![ab, cx, g_ab, g_cx]);
            c = nc;
        }
        (s, gs)
    })
}

/// Two bit lists: the result bits and their `GoodBool` witnesses.
pub type BitPair = (Vec<Expr>, Vec<Expr>);
/// The result bits and witnesses from both operands' bits and witnesses.
pub type Bits4<'a> = &'a dyn Fn(&[Expr], &[Expr], &[Expr], &[Expr]) -> BitPair;

/// `(proof, type)` of `Pi x y. GoodBv x -> GoodBv y -> GoodBv (vec x y)` for a binary vector operation
/// whose result bits and their `GoodBool` witnesses `bits(a, b, ga, gb)` are built from the operands'.
pub fn good_vec(n: usize, vec: Expr, bits: Bits4) -> (Expr, Expr) {
    // `GoodBv (add x y)` is a Sort3 claim, so it cannot be a motive for the witnesses (`Bv -> Sort2`):
    // take the claim's own `P` and `st` first, then eliminate `gx` and `gy` into `P (add x' y')`.
    // ctx: x, y, gx, gy, P, st, a_0.., ga_0.., b_0.., gb_0..
    let da = 6 + 2 * n;
    let db = da + 2 * n;
    let a = |i: usize| var((db - 1 - (6 + i)) as u32);
    let ga = |i: usize| var((db - 1 - (6 + n + i)) as u32);
    let b = |i: usize| var((db - 1 - (da + i)) as u32);
    let gb = |i: usize| var((db - 1 - (da + n + i)) as u32);
    let (s, gs) = bits(
        &(0..n).map(a).collect::<Vec<_>>(),
        &(0..n).map(b).collect::<Vec<_>>(),
        &(0..n).map(ga).collect::<Vec<_>>(),
        &(0..n).map(gb).collect::<Vec<_>>(),
    );
    let m = s.len(); // the result width
    let st_b = var((db - 1 - 5) as u32);
    let step_y = binders(n, apps(st_b, s.into_iter().chain(gs).collect()));
    let a_da = |i: usize| var((da - 1 - (6 + i)) as u32);
    let mka = church_tuple(&(0..n).map(|i| shift(&a_da(i), 0, 1)).collect::<Vec<_>>());
    // under the `y'` binder at depth da + 1: P = var(da - 1 - 4 + 1)
    let motive_y = lam(bv_ty(n), app(var((da - 4) as u32), app2(vec, mka, var(0))));
    let gy = var((da - 1 - 3) as u32);
    let step_x = binders(n, app2(gy, motive_y, step_y));
    // under the `x'` binder at depth 7: P = var 2, y = var 5
    let motive_x = lam(bv_ty(n), app(var(2), app2(vec, var(0), var(5))));
    let body = app2(var(3), motive_x, step_x);
    let proof = lam(bv_ty(n), lam(bv_ty(n), lam(app(good_bv(n), var(1)), lam(app(good_bv(n), var(1)),
        lam(arrow(bv_ty(m), sort(2)), lam(good_bv_step(m), body))))));
    let ty = pi(bv_ty(n), pi(bv_ty(n), arrow(app(good_bv(n), var(1)), arrow(app(good_bv(n), var(0)),
        app(good_bv(m), app2(vec, var(1), var(0)))))));
    (proof, ty)
}

/// `Pi a b. GoodBv a -> GoodBv b -> GoodBv_n (lt_word a b)`: `good_sub`'s borrow chain, keeping only the last borrow, then
/// `n - 1` false bits.
pub fn good_lt_word(n: usize) -> (Expr, Expr) {
    let [g_and, g_or, g_xor] = [AND_TRUTH, OR_TRUTH, XOR_TRUTH].map(gate_witness);
    good_vec(n, lt_word(n), &move |a, b, ga, gb| {
        let (mut c, mut gc) = (f(), good_bit(false));
        for i in 0..n {
            let p = xor(a[i], t());
            let gp = apps(g_xor, vec![a[i], t(), ga[i], good_bit(true)]);
            let x2 = xor(p, b[i]);
            let gx2 = apps(g_xor, vec![p, b[i], gp, gb[i]]);
            let (ab, g_ab) = (and(p, b[i]), apps(g_and, vec![p, b[i], gp, gb[i]]));
            let (cx, g_cx) = (and(c, x2), apps(g_and, vec![c, x2, gc, gx2]));
            gc = apps(g_or, vec![ab, cx, g_ab, g_cx]);
            c = or(ab, cx);
        }
        let (mut bits, mut goods) = (vec![c], vec![gc]);
        bits.resize(n, f());
        goods.resize(n, good_bit(false));
        (bits, goods)
    })
}

/// Closed `Pi v_0..v_(k-1). GoodBool v_0 -> .. -> GoodBool v_(k-1) -> body(v)`, by case analysis on all `k`
/// bits; `leaf(values)` proves `body(literal bits)`. Every node's motive applies one closed `P = \v. body(v)`, so the
/// kernel types `body` once rather than at each of the 2^k - 1 nodes (docs/tier-cycle/, "One motive for a case tree").
pub fn lemma_n(k: usize, body: &dyn Fn(&[Expr]) -> Expr, leaf: &dyn Fn(&[bool]) -> Expr) -> (Expr, Expr) {
    (lemma_tree(k, 0, body, leaf, None), lemma_n_ty(k, body))
}

/// A `lemma_tree` cut: from a node's values and its bits in the proof's context (a literal, or the proof's variable for an open bit), a proof of the node, if any.
pub type Cut<'a> = &'a dyn Fn(&[Option<bool>], &[Expr]) -> Option<Expr>;

/// `lemma_n`'s proof, splitting the bits `lead..k` first, then `0..lead`; where `cut(values, bits)` is `Some` it proves
/// that node's `body(bits)` outright, with no split below.
pub fn lemma_tree(k: usize, lead: usize, body: &dyn Fn(&[Expr]) -> Expr, leaf: &dyn Fn(&[bool]) -> Expr, cut: Option<Cut>) -> Expr {
    fn elim(k: usize, lead: usize, p: &Expr, leaf: &dyn Fn(&[bool]) -> Expr, cut: Option<Cut>, vals: &mut Vec<Option<bool>>) -> Expr {
        if let Some(cut) = cut {
            // outside the motive binder, v_m is var(2k - 1 - m)
            let bits: Vec<Expr> = (0..k).map(|m| vals[m].map_or_else(|| var((2 * k - 1 - m) as u32), bit)).collect();
            if let Some(done) = cut(vals, &bits) {
                return done;
            }
        }
        let Some(j) = (lead..k).chain(0..lead).find(|&m| vals[m].is_none()) else {
            return leaf(&vals.iter().map(|v| v.unwrap()).collect::<Vec<_>>());
        };
        // inside the motive binder, v_m is var(2k - m) (shifted once)
        let args: Vec<Expr> = (0..k)
            .map(|m| if m == j { var(0) } else { vals[m].map_or_else(|| var((2 * k - m) as u32), bit) })
            .collect();
        let motive = lam(bool0(), apps(*p, args));
        vals[j] = Some(true);
        let on_true = elim(k, lead, p, leaf, cut, vals);
        vals[j] = Some(false);
        let on_false = elim(k, lead, p, leaf, cut, vals);
        vals[j] = None;
        app3(var((k - 1 - j) as u32), motive, on_true, on_false)
    }
    let mut p = body(&(0..k).map(|m| var((k - 1 - m) as u32)).collect::<Vec<_>>());
    for _ in 0..k {
        p = lam(bool0(), p);
    }
    let mut proof = elim(k, lead, &p, leaf, cut, &mut vec![None; k]);
    for _ in 0..k {
        proof = lam(app(good_bool(), var(k as u32 - 1)), proof);
    }
    for _ in 0..k {
        proof = lam(bool0(), proof);
    }
    proof
}

/// `lemma_n`'s statement alone: `Pi v_0..v_(k-1). GoodBool v_0 -> .. -> GoodBool v_(k-1) -> body(v)`.
pub fn lemma_n_ty(k: usize, body: &dyn Fn(&[Expr]) -> Expr) -> Expr {
    let mut ty = body(&(0..k).map(|m| var((2 * k - 1 - m) as u32)).collect::<Vec<_>>());
    for _ in 0..k {
        ty = pi(app(good_bool(), var(k as u32 - 1)), ty);
    }
    for _ in 0..k {
        ty = pi(bool0(), ty);
    }
    ty
}

/// The reduced ordered decision diagram of a truth table over `nv` variables: nodes `(level, hi, lo)` with ids from 2
/// (0 is false, 1 is true), and the root id. A node whose two children coincide is skipped.
pub struct TabBdd {
    pub nodes: Vec<(usize, usize, usize)>,
    pub root: usize,
}

pub fn tab_bdd(nv: usize, tab: &dyn Fn(&[bool]) -> bool) -> TabBdd {
    fn go(nv: usize, tab: &dyn Fn(&[bool]) -> bool, fixed: &mut Vec<bool>, nodes: &mut Vec<(usize, usize, usize)>, unique: &mut hashbrown::HashMap<(usize, usize, usize), usize>) -> usize {
        if fixed.len() == nv {
            return tab(fixed) as usize;
        }
        let level = fixed.len();
        fixed.push(true);
        let hi = go(nv, tab, fixed, nodes, unique);
        fixed.pop();
        fixed.push(false);
        let lo = go(nv, tab, fixed, nodes, unique);
        fixed.pop();
        if hi == lo {
            return hi;
        }
        *unique.entry((level, hi, lo)).or_insert_with(|| {
            nodes.push((level, hi, lo));
            nodes.len() + 1
        })
    }
    let mut nodes = vec![];
    let root = go(nv, tab, &mut vec![], &mut nodes, &mut Default::default());
    TabBdd { nodes, root }
}

/// The closed lambda of a truth table given as its `2^k` rows (`index_of` order, first variable most significant), whose
/// body is the table's reduced decision diagram as nested `mux`es. Built once per truth table (`gen_memo`): a case tree
/// states the same tables at every leaf. The memo's key is every row, so a caller that applies one table many times keeps
/// the lambda (`StepProof`).
pub fn table_body(rows: Vec<bool>) -> Expr {
    thread_local! {
        static BODIES: GenMemo<Vec<bool>, Expr> = Default::default();
    }
    let k = rows.len().trailing_zeros() as usize;
    debug_assert_eq!(rows.len(), 1 << k, "a truth table has 2^k rows");
    gen_memo(&BODIES, rows, |rows| {
        let d = tab_bdd(k, &|b| rows[b.iter().fold(0, |a, x| a * 2 + *x as usize)]);
        let bv: Vec<Expr> = (0..k).map(|i| var((k - 1 - i) as u32)).collect();
        let mut exprs: Vec<Expr> = vec![f(), t()];
        for &(level, hi, lo) in &d.nodes {
            exprs.push(mux(bv[level], exprs[hi], exprs[lo]));
        }
        let mut body = exprs[d.root];
        for _ in 0..k {
            body = lam(bool0(), body);
        }
        body
    })
}

/// The Shannon expansion of a truth table over `vars`.
pub fn table_expr(vars: &[Expr], tab: &dyn Fn(&[bool]) -> bool) -> Expr {
    fn go(vars: &[Expr], tab: &dyn Fn(&[bool]) -> bool, fixed: &mut Vec<bool>) -> Expr {
        if fixed.len() == vars.len() {
            return bit(tab(fixed));
        }
        let c = vars[fixed.len()];
        fixed.push(true);
        let hi = go(vars, tab, fixed);
        fixed.pop();
        fixed.push(false);
        let lo = go(vars, tab, fixed);
        fixed.pop();
        mux(c, hi, lo)
    }
    go(vars, tab, &mut vec![])
}

pub fn sum3(a: Expr, b: Expr, c: Expr) -> Expr {
    xor(xor(a, b), c)
}
pub fn maj(a: Expr, b: Expr, c: Expr) -> Expr {
    or(and(a, b), and(c, xor(a, b)))
}
/// Table over `[a, b, z, p, q]` (state total `p + 2q`): the output bit (0), the next `p` (1) or next `q` (2).
pub fn assoc_table(which: usize, v: &[bool]) -> bool {
    let m = v[0] as u32 + v[1] as u32 + v[2] as u32 + v[3] as u32 + 2 * v[4] as u32;
    let next = m / 2;
    match which {
        0 => m % 2 == 1,
        1 => next % 2 == 1,
        _ => next >= 2,
    }
}
/// The left or right side's output bit (0), next `xor` (1) or next `and` (2) of its two carries, from `[a, b, z, c, d]`
/// (for the right side `c`, `d` are its `e`, `f`).
pub fn assoc_side(left: bool, which: usize, v: &[Expr]) -> Expr {
    let (a, b, z, c, d) = (v[0], v[1], v[2], v[3], v[4]);
    let (out, c2, d2) = if left {
        let s = sum3(a, b, c);
        (sum3(s, z, d), maj(a, b, c), maj(s, z, d))
    } else {
        let t = sum3(b, z, c);
        (sum3(a, t, d), maj(b, z, c), maj(a, t, d))
    };
    match which {
        0 => out,
        1 => xor(c2, d2),
        _ => and(c2, d2),
    }
}
/// `G_which(a, b, z, p, q)`.
pub fn assoc_g(which: usize, v: &[Expr]) -> Expr {
    table_expr(v, &|bits| assoc_table(which, bits))
}

/// A `Bool0` expression with its `GoodBool` witness.
#[derive(Clone)]
pub struct Gb {
    pub e: Expr,
    pub g: Expr,
}
/// Two-input gates by truth table (`gate_circuit`'s) over some value: the proof-term builder (`GoodOps`, over `Gb`)
/// and plain evaluation (church-bv's `Bools`) share the adder built from them.
pub trait Gates {
    type S: Clone;
    fn gate(&self, truth: u8, x: &Self::S, y: &Self::S) -> Self::S;
    fn konst(&self, b: bool) -> Self::S;
    fn sum3(&self, a: &Self::S, b: &Self::S, c: &Self::S) -> Self::S {
        let ab = self.gate(XOR_TRUTH, a, b);
        self.gate(XOR_TRUTH, &ab, c)
    }
    fn maj(&self, a: &Self::S, b: &Self::S, c: &Self::S) -> Self::S {
        let (ab, x) = (self.gate(AND_TRUTH, a, b), self.gate(XOR_TRUTH, a, b));
        let cx = self.gate(AND_TRUTH, c, &x);
        self.gate(OR_TRUTH, &ab, &cx)
    }
}
/// The gates over `Gb`: each output carries the gate's witness applied to its operands'.
pub struct GoodOps;
impl Gates for GoodOps {
    type S = Gb;
    fn gate(&self, truth: u8, x: &Gb, y: &Gb) -> Gb {
        Gb { g: apps(gate_witness(truth), vec![x.e, y.e, x.g, y.g]), e: gate_app(truth, x.e, y.e) }
    }
    fn konst(&self, b: bool) -> Gb {
        Gb { e: bit(b), g: good_bit(b) }
    }
}

// ---- Commutativity: `add x y = add y x` for `x`, `y` with `GoodBv` witnesses.

/// Closed proof of `Pi a b c c'. GoodBool a -> GoodBool b -> Id(c, c') -> Id(F(a,b,c), F(b,a,c'))`,
/// by case analysis on `a` and `b` only (`c`, `c'` stay symbolic). Each leaf is a congruence in
/// the last argument; the swap `F(a,b,_)` vs `F(b,a,_)` is closed by conversion once `a`, `b` are
/// literal bits (it is valid only for an `F` that is commutative in its first two arguments).
pub fn comm_lemma(ff: &dyn Fn(Expr, Expr, Expr) -> Expr) -> Expr {
    // ctx [a, b, c, c', ga, gb]
    fn elim(ff: &dyn Fn(Expr, Expr, Expr) -> Expr, vals: [Option<bool>; 2]) -> Expr {
        let which = match vals.iter().position(|v| v.is_none()) {
            Some(w) => w,
            None => {
                let (av, bv) = (bit(vals[0].unwrap()), bit(vals[1].unwrap()));
                let fmap = lam(bool0(), ff(av, bv, var(0)));
                // under the \p binder: c = var 4, c' = var 3
                return lam(id(bool0(), var(3), var(2)), cong1(&bool0(), &bool0(), &fmap, var(4), var(3), var(0)));
            }
        };
        // motive at depth 7 (inside its own binder): c = var 4, c' = var 3
        let operand = |k: usize| match vals[k] {
            _ if k == which => var(0),
            Some(v) => bit(v),
            None => var(6 - k as u32),
        };
        let (x, y) = (operand(0), operand(1));
        let body = pi(
            id(bool0(), var(4), var(3)),
            id(
                bool0(),
                shift(&ff(x, y, var(4)), 0, 1),
                shift(&ff(y, x, var(3)), 0, 1),
            ),
        );
        let motive = lam(bool0(), body);
        let g = var(1 - which as u32);
        let mut vt = vals;
        vt[which] = Some(true);
        let mut vf = vals;
        vf[which] = Some(false);
        app3(g, motive, elim(ff, vt), elim(ff, vf))
    }
    let body = elim(ff, [None, None]);
    lam(bool0(), lam(bool0(), lam(bool0(), lam(bool0(),
        lam(app(good_bool(), var(3)), lam(app(good_bool(), var(3)), body))))))
}

/// `(proof, statement)` of `Pi x y. GoodBv x -> GoodBv y -> Id(Bv_n, add x y, add y x)`.
/// `wrong` changes the statement's right-hand side to `add x x`, which the proof must not check against.
pub fn add_comm_proof(n: usize, wrong: bool) -> (Expr, Expr) {
    let carry = |a: Expr, b: Expr, c: Expr| or(and(a, b), and(c, xor(a, b)));
    let sum = |a: Expr, b: Expr, c: Expr| xor(xor(a, b), c);
    let cc = comm_lemma(&carry);
    let sc = comm_lemma(&sum);
    // ctx: x, y, gx, gy, a_0.., ga_0.., b_0.., gb_0..
    let d1 = 4 + 2 * n;
    let d2 = d1 + 2 * n;
    let a = |i: usize| var((d2 - 1 - (4 + i)) as u32);
    let ga = |i: usize| var((d2 - 1 - (4 + n + i)) as u32);
    let b = |i: usize| var((d2 - 1 - (d1 + i)) as u32);
    let gb = |i: usize| var((d2 - 1 - (d1 + n + i)) as u32);
    // c_i = carry of add (mk a) (mk b); c'_i = carry of add (mk b) (mk a); pc_i : Id(c_i, c'_i)
    let mut c = vec![f()];
    let mut c2 = vec![f()];
    let mut pc = vec![refl(f())];
    let (mut s, mut s2, mut e) = (vec![], vec![], vec![]);
    for i in 0..n {
        s.push(sum(a(i), b(i), c[i]));
        s2.push(sum(b(i), a(i), c2[i]));
        e.push(apps(sc, vec![a(i), b(i), c[i], c2[i], ga(i), gb(i), pc[i]]));
        let (nc, nc2) = (carry(a(i), b(i), c[i]), carry(b(i), a(i), c2[i]));
        pc.push(apps(cc, vec![a(i), b(i), c[i], c2[i], ga(i), gb(i), pc[i]]));
        c.push(nc);
        c2.push(nc2);
    }
    // f_n = \u_0..u_(n-1). \C k. k u_0 .. u_(n-1)
    let fbody = bits_to_bv(n);
    let step_y = binders(n, cong_n(&bool0(), &bv_ty(n), &fbody, &s, &s2, e));
    // inside the a-step (depth d1): eliminate y
    let a1 = |i: usize| var((d1 - 1 - (4 + i)) as u32);
    let mka = church_tuple(&(0..n).map(|i| shift(&a1(i), 0, 1)).collect::<Vec<_>>());
    let motive_y = lam(bv_ty(n), id(bv_ty(n), app2(add(n), mka, var(0)), app2(add(n), var(0), mka)));
    let gy = var((d1 - 1 - 3) as u32);
    let step_x = binders(n, app2(gy, motive_y, step_y));
    let rhs = |x: Expr, y: Expr| if wrong { app2(add(n), x, x) } else { app2(add(n), y, x) };
    // depth 5 (inside the motive binder): x' = var 0, y = var 3
    let motive_x = lam(bv_ty(n), id(bv_ty(n), app2(add(n), var(0), var(3)), rhs(var(0), var(3))));
    let body = app2(var(1), motive_x, step_x);
    let proof = lam(bv_ty(n), lam(bv_ty(n), lam(app(good_bv(n), var(1)), lam(app(good_bv(n), var(1)), body))));
    // statement at ctx [x, y, gx, gy]: x = var 3, y = var 2
    let stmt = pi(bv_ty(n), pi(bv_ty(n), pi(app(good_bv(n), var(1)), pi(app(good_bv(n), var(1)),
        id(bv_ty(n), app2(add(n), var(3), var(2)), rhs(var(3), var(2)))))));
    (proof, stmt)
}

/// `(proof, type)` of `Pi x y. GoodBv x -> GoodBv y -> GoodBv (bitwise n truth x y)`.
pub fn good_gate_bv(truth: u8, n: usize) -> (Expr, Expr) {
    let g = gate_witness(truth);
    good_vec(n, bitwise(n, truth), &move |a, b, ga, gb| {
        let s = (0..n).map(|i| gate_app(truth, a[i], b[i])).collect();
        let gs = (0..n).map(|i| apps(g, vec![a[i], b[i], ga[i], gb[i]])).collect();
        (s, gs)
    })
}

// ---- Associativity of `add` (search note section 11). The two sides keep separate carry states, (c, d) for
// `add (add x y) z` and (e, f) for `add x (add y z)`. Only the *total* matters: c + d = e + f, encoded as the
// pair (xor c d, and c d). Each side's output bit and next pair is a fixed function of (a, b, z, xor, and)
// (a 5-variable case analysis with `refl` leaves, no hypotheses), so the two sides agree by `cong_n` on the
// two equalities carried from the previous bit.

/// `(proof, statement)` of `Pi x y z. GoodBv x -> GoodBv y -> GoodBv z -> Id(Bv_n, add (add x y) z, add x (add y z))`.
/// `wrong` states `add x (add y y)` on the right instead, which the proof must not check against.
pub fn add_assoc_proof(n: usize, wrong: bool) -> (Expr, Expr) {
    // six lemmas, by (left, which) over [a, b, z, c, d]: Id(F(c, d), G_which(a, b, z, xor c d, and c d))
    let lemma = |left: bool, which: usize| {
        lemma_n(
            5,
            &move |v| {
                let p = xor(v[3], v[4]);
                let q = and(v[3], v[4]);
                id(bool0(), assoc_side(left, which, v), assoc_g(which, &[v[0], v[1], v[2], p, q]))
            },
            &move |bits| refl(assoc_side(left, which, &bits.iter().map(|b| bit(*b)).collect::<Vec<_>>())),
        )
        .0
    };
    let lem: Vec<Vec<Expr>> = [true, false].iter().map(|&l| (0..3).map(|w| lemma(l, w)).collect()).collect();
    let gops = GoodOps;
    // ctx: x y z gx gy gz | a.. ga.. | b.. gb.. | z.. gz..
    let d1 = 6 + 2 * n;
    let d2 = 6 + 4 * n;
    let d3 = 6 + 6 * n;
    let at = |d: usize, pos: usize| var((d - 1 - pos) as u32);
    let a = |i: usize| at(d3, 6 + i);
    let ga = |i: usize| at(d3, 6 + n + i);
    let b = |i: usize| at(d3, 6 + 2 * n + i);
    let gb = |i: usize| at(d3, 6 + 3 * n + i);
    let z = |i: usize| at(d3, 6 + 4 * n + i);
    let gz = |i: usize| at(d3, 6 + 5 * n + i);
    let bl = bool0();
    let tr = |x: &Expr, y: &Expr, w: &Expr, p: Expr, q: Expr| trans_proof(&bl, x, y, w, p, q);
    let false_gb = Gb { e: f(), g: good_bit(false) };
    let (mut cl, mut dl, mut er, mut fr) = (false_gb.clone(), false_gb.clone(), false_gb.clone(), false_gb);
    let mut ip = refl(xor(f(), f()));
    let mut iq = refl(and(f(), f()));
    let (mut s1, mut s2, mut e) = (vec![], vec![], vec![]);
    for i in 0..n {
        let (ab, bb, zb) = (Gb { e: a(i), g: ga(i) }, Gb { e: b(i), g: gb(i) }, Gb { e: z(i), g: gz(i) });
        let (pl, ql) = (xor(cl.e, dl.e), and(cl.e, dl.e));
        let (pr, qr) = (xor(er.e, fr.e), and(er.e, fr.e));
        let abz = [a(i), b(i), z(i)];
        let inst = |left: bool, which: usize, c: &Gb, d: &Gb| {
            apps(lem[if left { 0 } else { 1 }][which], vec![
                a(i), b(i), z(i), c.e, d.e, ga(i), gb(i), gz(i), c.g, d.g,
            ])
        };
        let g_at = |which: usize, p: Expr, q: Expr| assoc_g(which, &[abz[0], abz[1], abz[2], p, q]);
        // Id(G(left state), G(right state)) from the two carried equalities
        let link = |which: usize, ip: &Expr, iq: &Expr| {
            let fmap = lam(bl, lam(bl, assoc_g(which, &[shift(&abz[0], 0, 2), shift(&abz[1], 0, 2), shift(&abz[2], 0, 2), var(1), var(0)])));
            cong_n(&bl, &bl, &fmap, &[pl, ql], &[pr, qr], vec![*ip, *iq])
        };
        // (F_left, F_right, proof of Id(F_left, F_right)) for `which`
        let eq = |which: usize| {
            let fl = assoc_side(true, which, &[abz[0], abz[1], abz[2], cl.e, dl.e]);
            let frr = assoc_side(false, which, &[abz[0], abz[1], abz[2], er.e, fr.e]);
            let (gl, gr) = (g_at(which, pl, ql), g_at(which, pr, qr));
            let right_back = sym(&bl, &frr, &gr, inst(false, which, &er, &fr));
            let mid = tr(&gl, &gr, &frr, link(which, &ip, &iq), right_back);
            let proof = tr(&fl, &gl, &frr, inst(true, which, &cl, &dl), mid);
            (fl, frr, proof)
        };
        let (fl0, fr0, p_out) = eq(0);
        let (_, _, p_p) = eq(1);
        let (_, _, p_q) = eq(2);
        s1.push(fl0);
        s2.push(fr0);
        e.push(p_out);
        ip = p_p;
        iq = p_q;
        let s = gops.sum3(&ab, &bb, &cl);
        let (ncl, ndl) = (gops.maj(&ab, &bb, &cl), gops.maj(&s, &zb, &dl));
        let t = gops.sum3(&bb, &zb, &er);
        let (ner, nfr) = (gops.maj(&bb, &zb, &er), gops.maj(&ab, &t, &fr));
        cl = ncl;
        dl = ndl;
        er = ner;
        fr = nfr;
    }
    let fbody = bits_to_bv(n);
    let step_z = binders(n, cong_n(&bool0(), &bv_ty(n), &fbody, &s1, &s2, e));
    let ad = add(n);
    let claim = |x: Expr, y: Expr, zz: Expr| {
        let rhs_z = if wrong { y } else { zz };
        id(bv_ty(n), app2(ad, app2(ad, x, y), zz), app2(ad, x, app2(ad, y, rhs_z)))
    };
    let mk_at = |d: usize, first: usize, extra: i32| church_tuple(&(0..n).map(|i| shift(&at(d, first + i), 0, extra)).collect::<Vec<_>>());
    // at depth d2: eliminate gz into a motive over z'
    let motive_z = lam(bv_ty(n), claim(mk_at(d2, 6, 1), mk_at(d2, 6 + 2 * n, 1), var(0)));
    let step_y = binders(n, app2(at(d2, 5), motive_z, step_z));
    // at depth d1: eliminate gy into a motive over y'
    let motive_y = lam(bv_ty(n), claim(mk_at(d1, 6, 1), var(0), shift(&at(d1, 2), 0, 1)));
    let step_x = binders(n, app2(at(d1, 4), motive_y, step_y));
    let motive_x = lam(bv_ty(n), claim(var(0), var(5), var(4)));
    let body = app2(var(2), motive_x, step_x);
    let g = |v: u32| app(good_bv(n), var(v));
    let proof = lam(bv_ty(n), lam(bv_ty(n), lam(bv_ty(n), lam(g(2), lam(g(2), lam(g(2), body))))));
    let stmt = pi(bv_ty(n), pi(bv_ty(n), pi(bv_ty(n), pi(g(2), pi(g(2), pi(g(2), claim(var(5), var(4), var(3))))))));
    (proof, stmt)
}

#[cfg(test)]
mod tests;
