use super::*;

/// A multiply-rotate hasher (the kernel's `PtrHasher` scheme) for the memos' small keys.
#[derive(Default)]
pub struct Fx(u64);
impl std::hash::Hasher for Fx {
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_usize(*b as usize);
        }
    }
    fn write_usize(&mut self, x: usize) {
        self.0 = (self.0.rotate_left(5) ^ x as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

/// A builder memo: one thread's values by key, for the current interning generation (`intern_generation`).
pub type GenMemo<K, V> = std::cell::RefCell<(u32, std::collections::HashMap<K, V, std::hash::BuildHasherDefault<Fx>>)>;

/// `build()` once per key, interning generation and thread. A term built in one generation is not canonical in the
/// next, so the memo empties when the generation changes; rebuilding re-interns every node, which is what it saves.
pub fn gen_memo<K: std::hash::Hash + Eq, V: Clone>(memo: &'static std::thread::LocalKey<GenMemo<K, V>>, key: K, build: impl FnOnce(&K) -> V) -> V {
    let g = tatic_kernel::intern_generation();
    let hit = memo.with(|c| {
        let mut c = c.borrow_mut();
        if c.0 != g {
            *c = (g, Default::default());
        }
        c.1.get(&key).cloned()
    });
    // built outside the borrow: a builder may use the same memo (a gate constant uses other constants)
    hit.unwrap_or_else(|| {
        let v = build(&key);
        memo.with(|c| c.borrow_mut().1.insert(key, v.clone()));
        v
    })
}

thread_local! {
    static CONSTANTS: GenMemo<(usize, usize), Expr> = Default::default();
}

/// The closed constant `build` makes, built once per generation and keyed by the function's address: the machine proofs
/// use the gates millions of times. A function with two addresses (two codegen units) only builds an equal term twice.
pub fn constant(build: fn() -> Expr) -> Expr {
    gen_memo(&CONSTANTS, (build as usize, 0), |_| build())
}

/// `constant` for a family of closed terms, one per `n` (a width): the gate's statement asks for the word type and the
/// operator circuits at every instruction.
pub fn constant_n(build: fn(usize) -> Expr, n: usize) -> Expr {
    gen_memo(&CONSTANTS, (build as usize, n), |&(_, n)| build(n))
}

/// `Pi C. C -> C -> C`, written without `arrow`: its codomain shift ran at every call, and building the motives of the
/// case-tree lemmas calls this millions of times.
pub fn bool0() -> Expr {
    constant(|| pi(sort(0), pi(var(0), pi(var(1), var(2)))))
}
pub fn t() -> Expr {
    constant(|| lam(sort(0), lam(var(0), lam(var(1), var(1)))))
}
pub fn f() -> Expr {
    constant(|| lam(sort(0), lam(var(0), lam(var(1), var(0)))))
}
pub fn bit(b: bool) -> Expr {
    if b { t() } else { f() }
}
pub fn bool2(body: Expr) -> Expr {
    // \a b : Bool0. \C t f. body   ctx [a,b,C,t,f]: f=0 t=1 C=2 b=3 a=4
    lam(bool0(), lam(bool0(), lam(sort(0), lam(var(0), lam(var(1), body)))))
}
pub fn and(a: Expr, b: Expr) -> Expr { gate_app(AND_TRUTH, a, b) }
pub fn or(a: Expr, b: Expr) -> Expr { gate_app(OR_TRUTH, a, b) }
pub fn xor(a: Expr, b: Expr) -> Expr { gate_app(XOR_TRUTH, a, b) }

/// A two-input gate as its truth table: bit `(a << 1) | b` is the output at `a`, `b` (church-bv's `OP_INFO` rows hold one).
pub const AND_TRUTH: u8 = 0b1000;
pub const OR_TRUTH: u8 = 0b1110;
pub const XOR_TRUTH: u8 = 0b0110;
pub const fn truth_bit(tt: u8, a: bool, b: bool) -> bool {
    tt >> (((a as u8) << 1) | b as u8) & 1 == 1
}
/// The closed gate `\a b : Bool0. ..` of a truth table (`truth < 16`), built once per generation: a case on `a`, then
/// on `b`, where a `b` case whose two leaves agree is that leaf.
pub fn gate_circuit(truth: u8) -> Expr {
    constant_n(
        |tt| {
            // ctx of `bool2`: f=0 t=1 C=2 b=3 a=4
            let leaf = |v: bool| if v { var(1) } else { var(0) };
            let on_b = |a: bool| {
                let (x, y) = (truth_bit(tt as u8, a, true), truth_bit(tt as u8, a, false));
                if x == y { leaf(x) } else { app3(var(3), var(2), leaf(x), leaf(y)) }
            };
            bool2(app3(var(4), var(2), on_b(true), on_b(false)))
        },
        truth as usize,
    )
}
pub fn gate_app(truth: u8, a: Expr, b: Expr) -> Expr {
    app2(gate_circuit(truth), a, b)
}

/// The `n` low bits set (`n` up to 128).
pub fn low_bits(n: usize) -> u128 {
    if n >= 128 { u128::MAX } else { (1u128 << n) - 1 }
}

/// Bool0 -> ... -> Bool0 -> C (n arrows), in a context whose top variable is C. Written without `arrow`, like `bool0`:
/// nested, each arrow shifted the whole chain below it, n^2 / 2 node shifts per call.
pub fn karrow(n: usize) -> Expr {
    (0..n).fold(var(n as u32), |body, _| pi(bool0(), body))
}
pub fn bv_ty(n: usize) -> Expr {
    constant_n(|n| pi(sort(1), arrow(karrow(n), var(0))), n)
}
pub fn apps(mut f: Expr, args: Vec<Expr>) -> Expr {
    for a in args {
        f = app(f, a);
    }
    f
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
/// Literal: \C k. k b0 .. b(n-1), least significant bit first.
pub fn lit(n: usize, v: u128) -> Expr {
    let bits = (0..n).map(|i| bit((v >> i) & 1 == 1)).collect();
    lam(sort(1), lam(karrow(n), apps(var(0), bits)))
}
/// \a b. \C k. a C (\a0..a(n-1). b C (\b0..b(n-1). k s0 .. s(n-1)))  with ripple-carry sums.
pub fn add(n: usize) -> Expr {
    ripple(n, false)
}
/// `a - b` (mod 2^n) as a ripple-borrow chain: the same circuit with the borrow `maj(~a, b, borrow)` as carry.
pub fn sub(n: usize) -> Expr {
    ripple(n, true)
}
/// `lt_u a b` as a one-bit vector (a `Bool0` result would live one universe below the claims about it): the final
/// borrow of the ripple-borrow chain of `a - b`, set iff `a < b` as unsigned numbers.
pub fn lt_u(n: usize) -> Expr {
    let d = 4 + 2 * n; // depth at the innermost body: a b C k a0.. b0..
    let v = |pos: usize| var((d - 1 - pos) as u32);
    let mut carry = f();
    for i in 0..n {
        let (a, b) = (v(4 + i), v(4 + n + i));
        carry = ripple_carry(true, a, b, carry, xor(a, b));
    }
    let mut body = app(v(3), carry);
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    let mut inner = app2(var(n as u32 + 2), var(n as u32 + 1), body);
    for _ in 0..n {
        inner = lam(bool0(), inner);
    }
    let outer = app2(var(3), var(1), inner);
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(1), outer))))
}
/// `lt` on words: `lt_u(n)`'s one-bit result zero-extended to `n` bits (bit 0 the comparison, bits 1..n false).
pub fn lt_word(n: usize) -> Expr {
    let zext = lam(bool0(), apps(var(1), std::iter::once(var(0)).chain((1..n).map(|_| f())).collect()));
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(n), app2(app2(lt_u(n), var(3), var(2)), var(1), zext)))))
}
/// Signed `a < b`: `lt_u` on the operands with bit n-1 flipped, `\x y. lt_u (x ^ m) (y ^ m)` for `m` the sign bit.
pub fn lt_s(n: usize) -> Expr {
    let xorv = bitwise(n, XOR_TRUTH);
    let m = lit(n, 1u128 << (n - 1));
    lam(bv_ty(n), lam(bv_ty(n), app2(lt_u(n), app2(xorv, var(1), m), app2(xorv, var(0), m))))
}
/// Signed `a <= b` as `not (b < a)`: `\x y C k. lt_s y x C (\b. k (not b))`.
pub fn le_s(n: usize) -> Expr {
    // ctx [x, y, C, k]
    let k_not = lam(bool0(), app(var(1), not_(var(0))));
    let body = apps(lt_s(n), vec![var(2), var(3), var(1), k_not]);
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(1), body))))
}
/// `a == b` as a one-bit word: `\x y C k. k (eq_bv x y)`.
pub fn eq_bit(n: usize) -> Expr {
    let body = app(var(0), app2(eq_bv(n), var(3), var(2)));
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(1), body))))
}
/// A comparison `bit : V -> V -> Bv_1` as a word: its one-bit result zero-extended to `n` bits (`lt_word`'s shape).
fn zext_cmp(n: usize, bit: Expr) -> Expr {
    let zext = lam(bool0(), apps(var(1), std::iter::once(var(0)).chain((1..n).map(|_| f())).collect()));
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(n), app2(app2(bit, var(3), var(2)), var(1), zext)))))
}
/// Signed `a < b` on words (0 or 1).
pub fn lt_s_word(n: usize) -> Expr {
    zext_cmp(n, lt_s(n))
}
/// Signed `a <= b` on words (0 or 1).
pub fn le_s_word(n: usize) -> Expr {
    zext_cmp(n, le_s(n))
}
/// `a == b` on words (0 or 1).
pub fn eq_word(n: usize) -> Expr {
    zext_cmp(n, eq_bit(n))
}
/// `x != 0` as a one-bit word: `\x C k. k (not (eq_bv x 0))`; what an `if` tests of the word it pops.
pub fn nonzero(n: usize) -> Expr {
    let body = app(var(0), not_(app2(eq_bv(n), var(2), lit(n, 0))));
    lam(bv_ty(n), lam(sort(1), lam(karrow(1), body)))
}
/// `y != 0` as a one-bit word: `\x y C k. k (not (eq_bv y 0))`.
pub fn nonzero_second(n: usize) -> Expr {
    let body = app(var(0), not_(app2(eq_bv(n), var(2), lit(n, 0))));
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(1), body))))
}
/// `y != 0 and not (x = MIN and y = -1)` as a one-bit word, `div_s`'s domain (`i64.div_s` traps at both, the source errors):
/// `\x y C k. k (and (not (eq_bv y 0)) (not (and (eq_bv x MIN) (eq_bv y -1))))`.
pub fn div_domain(n: usize) -> Expr {
    // ctx [x, y, C, k]: x = var(3), y = var(2)
    let (min, all) = (1u128 << (n - 1), low_bits(n));
    let overflow = and(app2(eq_bv(n), var(3), lit(n, min)), app2(eq_bv(n), var(2), lit(n, all)));
    let body = app(var(0), and(not_(app2(eq_bv(n), var(2), lit(n, 0))), not_(overflow)));
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(1), body))))
}
/// The constant-true domain of a total row: `\x y. 1 : V -> V -> Bv_1`.
pub fn dom_true(n: usize) -> Expr {
    lam(bv_ty(n), lam(bv_ty(n), lit(1, 1)))
}
/// Wrapping `a * b` (mod 2^n): the shift-and-add rows of `mul_bits` as a `V -> V -> V` circuit.
pub fn mul(n: usize) -> Expr {
    bits_circuit(n, &move |x, y| mul_bits(n, x, y))
}
/// Signed `a % b` (`wrapping_rem`, `x % 0 = x`): `rem_s_bits` as a `V -> V -> V` circuit.
pub fn rem_s(n: usize) -> Expr {
    bits_circuit(n, &move |x, y| rem_s_bits(n, x, y))
}
/// Signed `a / b` (truncated): `div_s_bits` as a `V -> V -> V` circuit.
pub fn div_s(n: usize) -> Expr {
    bits_circuit(n, &move |x, y| div_s_bits(n, x, y))
}
/// The next carry (or borrow) of one position, given its operand bits, the incoming carry and `x = a ^ b`.
pub fn ripple_carry(sub: bool, a: Expr, b: Expr, c: Expr, x: Expr) -> Expr {
    if sub {
        let na = xor(a, t());
        or(and(na, b), and(c, xor(na, b)))
    } else {
        or(and(a, b), and(c, x))
    }
}
pub fn ripple(n: usize, sub: bool) -> Expr {
    let d = 4 + 2 * n; // depth at the innermost body: a b C k a0.. b0..
    let v = |pos: usize| var((d - 1 - pos) as u32);
    let k = v(3);
    let ai = |i: usize| v(4 + i);
    let bi = |i: usize| v(4 + n + i);
    let mut carry = f();
    let mut sums = Vec::new();
    for i in 0..n {
        let x = xor(ai(i), bi(i));
        sums.push(xor(x, carry));
        carry = ripple_carry(sub, ai(i), bi(i), carry, x);
    }
    let mut body = apps(k, sums);
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    // at depth 4 + n (inside a's bits): b = var(n+2), C = var(n+1)
    let mut inner = app2(var(n as u32 + 2), var(n as u32 + 1), body);
    for _ in 0..n {
        inner = lam(bool0(), inner);
    }
    // at depth 4: a = var(3), C = var(1)
    let outer = app2(var(3), var(1), inner);
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(n), outer))))
}

/// Like `add`, but each carry is bound once by `(\c. rest) carry_expr`, so the body stays O(n)
/// nodes instead of O(n^2) (a carry used twice per position is otherwise copied by every beta).
pub fn add_shared(n: usize) -> Expr {
    let d0 = 4 + 2 * n; // depth with all of a's and b's bits open
    let a_at = |j: usize, depth: usize| var((depth - 1 - (4 + j)) as u32);
    let b_at = |j: usize, depth: usize| var((depth - 1 - (4 + n + j)) as u32);
    let df = d0 + n.saturating_sub(1); // depth once c_1 .. c_(n-1) are bound
    let carry_at_final = |j: usize| if j == 0 { f() } else { var((n - 1 - j) as u32) };
    let sums = (0..n).map(|i| xor(xor(a_at(i, df), b_at(i, df)), carry_at_final(i))).collect();
    let mut body = apps(var((df - 1 - 3) as u32), sums);
    for i in (0..n.saturating_sub(1)).rev() {
        let depth = d0 + i; // i carries bound so far; c_i is var(0) when i >= 1
        let ci = if i == 0 { f() } else { var(0) };
        let x = xor(a_at(i, depth), b_at(i, depth));
        let e = or(and(a_at(i, depth), b_at(i, depth)), and(ci, x));
        body = app(lam(bool0(), body), e);
    }
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    let mut inner = app2(var(n as u32 + 2), var(n as u32 + 1), body);
    for _ in 0..n {
        inner = lam(bool0(), inner);
    }
    let outer = app2(var(3), var(1), inner);
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(n), outer))))
}

pub fn is_ok(r: Result<Expr, String>) -> bool {
    match r {
        Ok(_) => true,
        Err(m) => panic!("{}", m.chars().take(300).collect::<String>()),
    }
}


// ---- Circuits over operand bits: `bits_circuit` closes an output-bit function into a word operator (multiplication's
// shift-and-add partial products, `mul_bits`, summed by ripple adders, `add_rows`).

/// `\a b. \C k. a C (\a_i.. b C (\b_i.. k out_0 .. out_(n-1)))` where `outs(a_bits, b_bits)` gives the output bits.
pub fn bits_circuit(n: usize, outs: BitsFn) -> Expr {
    let d = 4 + 2 * n;
    let v = |pos: usize| var((d - 1 - pos) as u32);
    let a: Vec<Expr> = (0..n).map(|i| v(4 + i)).collect();
    let b: Vec<Expr> = (0..n).map(|i| v(4 + n + i)).collect();
    let mut body = apps(v(3), outs(&a, &b));
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    let mut inner = app2(var(n as u32 + 2), var(n as u32 + 1), body);
    for _ in 0..n {
        inner = lam(bool0(), inner);
    }
    lam(bv_ty(n), lam(bv_ty(n), lam(sort(1), lam(karrow(n), app2(var(3), var(1), inner)))))
}

/// `bits_circuit` for one operand: `\a. \C k. a C (\a_i.. k out_0 .. out_(n-1))`, of type `V -> V`.
pub fn bits_circuit1(n: usize, outs: &dyn Fn(&[Expr]) -> Vec<Expr>) -> Expr {
    let d = 3 + n; // depth at the innermost body: a C k a0..
    let v = |pos: usize| var((d - 1 - pos) as u32);
    let a: Vec<Expr> = (0..n).map(|i| v(3 + i)).collect();
    let mut body = apps(v(2), outs(&a));
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    lam(bv_ty(n), lam(sort(1), lam(karrow(n), app2(var(2), var(1), body))))
}

/// A barrel shifter: `stages` conditional shifts by `2^s`, stage `s` taken when bit `s` of the amount `b` is set. `src(cur, i, d)`
/// is bit `i` of the shifted word, given the current bits (`f()` past the end).
fn barrel(n: usize, a: &[Expr], b: &[Expr], src: &dyn Fn(&[Expr], usize, usize) -> Expr) -> Vec<Expr> {
    let mut cur = a.to_vec();
    for (s, &amt) in b.iter().enumerate().take(n.trailing_zeros() as usize) {
        cur = (0..n).map(|i| equality::mux(amt, src(&cur, i, 1 << s), cur[i])).collect();
    }
    cur
}

/// `a << (b mod n)` for a power-of-two `n` (wasm's shift count, the low `log2 n` bits of `b`), as a `V -> V -> V` circuit.
pub fn shl(n: usize) -> Expr {
    assert!(n.is_power_of_two(), "a shift is taken modulo the width: {n}");
    bits_circuit(n, &move |a, b| barrel(n, a, b, &|cur, i, d| if i >= d { cur[i - d] } else { f() }))
}
/// Logical `a >> (b mod n)`, likewise.
pub fn shr_u(n: usize) -> Expr {
    assert!(n.is_power_of_two(), "a shift is taken modulo the width: {n}");
    bits_circuit(n, &move |a, b| barrel(n, a, b, &|cur, i, d| if i + d < n { cur[i + d] } else { f() }))
}
/// `i32.wrap_i64` on an n-bit word: the low `min(32, n)` bits, the rest 0.
pub fn wrap(n: usize) -> Expr {
    bits_circuit1(n, &move |a| (0..n).map(|i| if i < n.min(32) { a[i] } else { f() }).collect())
}
/// `i64.extend_i32_u`: the identity (a word holding an `i32` has its high bits clear).
pub fn extend(n: usize) -> Expr {
    bits_circuit1(n, &|a| a.to_vec())
}

pub fn add_rows(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    let mut carry = f();
    let mut sums = vec![];
    for i in 0..a.len() {
        let x = xor(a[i], b[i]);
        sums.push(xor(x, carry));
        carry = ripple_carry(false, a[i], b[i], carry, x);
    }
    sums
}

pub type BitsFn<'a> = &'a dyn Fn(&[Expr], &[Expr]) -> Vec<Expr>;

/// `a` negated when `s` is set: `(a ^ s) + s`.
pub fn neg_if(a: &[Expr], s: Expr) -> Vec<Expr> {
    let xs: Vec<Expr> = a.iter().map(|&x| xor(x, s)).collect();
    let one: Vec<Expr> = (0..a.len()).map(|i| if i == 0 { s } else { f() }).collect();
    add_rows(&xs, &one)
}

/// The magnitudes' restoring division, one subtract-and-select row per dividend bit, MSB first: `(q, r)` with `q` the
/// quotient's bits (bit `i` is that row's `ge`) and `r` the remainder, both of the magnitudes `|a|` and `|b|` (`|MIN|`
/// is `2^(n-1)` as an unsigned word). Past `b = 0` the rows still run (`q` all ones, `r = |a|`), outside any domain.
fn restoring(n: usize, a: &[Expr], b: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let (ma, mb) = (neg_if(a, a[n - 1]), neg_if(b, b[n - 1]));
    let mut q: Vec<Expr> = vec![f(); n];
    let mut r: Vec<Expr> = vec![f(); n];
    for i in (0..n).rev() {
        // r2 = (r << 1) | ma[i]; r < mb <= 2^(n-1), so r2 < 2^n
        let r2: Vec<Expr> = (0..n).map(|j| if j == 0 { ma[i] } else { r[j - 1] }).collect();
        let mut borrow = f();
        let mut diff = Vec::with_capacity(n);
        for j in 0..n {
            let x = xor(r2[j], mb[j]);
            diff.push(xor(x, borrow));
            borrow = ripple_carry(true, r2[j], mb[j], borrow, x);
        }
        let ge = not_(borrow);
        q[i] = ge;
        r = (0..n).map(|j| mux(ge, diff[j], r2[j])).collect();
    }
    (q, r)
}

/// Signed remainder (`wrapping_rem`; the sign of the dividend; `x % 0 = x`, where the source errors and wasm traps).
pub fn rem_s_bits(n: usize, a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    neg_if(&restoring(n, a, b).1, a[n - 1])
}

/// Signed quotient (truncated toward zero; negative when the signs differ). Read only inside `div_s`'s domain (`div_domain`):
/// at `b = 0` and at `(MIN, -1)` the source errors and wasm traps.
pub fn div_s_bits(n: usize, a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    neg_if(&restoring(n, a, b).0, xor(a[n - 1], b[n - 1]))
}

pub fn mul_bits(n: usize, x: &[Expr], y: &[Expr]) -> Vec<Expr> {
    let row = |i: usize| -> Vec<Expr> { (0..n).map(|j| if j < i { f() } else { and(y[i], x[j - i]) }).collect() };
    (1..n).fold(row(0), |acc, i| add_rows(&acc, &row(i)))
}
