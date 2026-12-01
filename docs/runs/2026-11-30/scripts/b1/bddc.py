# b1 model M1 (see the docstring): levelled Scott BDD apply with the kernel memo as computed table.
r"""Reflected BDD checker, model M1: quasi-reduced levelled Scott-coded BDDs.
Node at level i (0 <= i < Lv): N lo hi = \C k. k lo hi, children at level i+1; level Lv holds a Church Bool.
apply A_i op u w (closed, levelled, unrolled: types would make A_i : BDD_i -> BDD_i -> BDD_i) recurses on both cofactors in lockstep.
Everything is closed data, so the kernel's closed-prefix machinery and node-keyed memos apply as in the real kernel."""
import threading, sys
import kern as K, church as ch
from kern import L, ap, Cn, closed, build, V
import time

class BddGates:
    def __init__(self, Lv):
        self.Lv = Lv; self.name = 'bdd%d' % Lv
        self.opT = closed(L(lambda C, t, f: t, 3)); self.opF = closed(L(lambda C, t, f: f, 3))
        self.op = dict(
            and_=closed(L(lambda a, b, C, t, f: ap(a, C, ap(b, C, t, f), f), 5)),
            or_=closed(L(lambda a, b, C, t, f: ap(a, C, t, ap(b, C, t, f)), 5)),
            xor_=closed(L(lambda a, b, C, t, f: ap(a, C, ap(b, C, f, t), ap(b, C, t, f)), 5)))
        S = Cn(K.con(0))
        self.N = closed(L(lambda lo, hi, C, k: ap(k, lo, hi), 4))
        self.A = [None] * (Lv + 1)
        self.A[Lv] = closed(L(lambda op, u, w: ap(op, u, w), 3))
        for i in range(Lv - 1, -1, -1):
            nxt = self.A[i + 1]
            self.A[i] = closed(L(lambda op, u, w: ap(u, S, L(lambda ul, uh: ap(w, S, L(lambda wl, wh:
                ap(self.N, ap(nxt, op, ul, wl), ap(nxt, op, uh, wh)), 2), ), 2)), 3))
        self.gate = {k: closed(L(lambda u, w, k=k: ap(self.A[0], self.op[k], u, w), 2)) for k in self.op}
        # constants (chains of redundant nodes, shared by hash-consing)
        self.Z = [None] * (Lv + 1); self.O = [None] * (Lv + 1)
        self.Z[Lv] = self.opF; self.O[Lv] = self.opT
        for i in range(Lv - 1, -1, -1):
            self.Z[i] = closed(ap(self.N, self.Z[i + 1], self.Z[i + 1]))
            self.O[i] = closed(ap(self.N, self.O[i + 1], self.O[i + 1]))
        self.vars = {}
    def T(self): return self.O[0]
    def F(self): return self.Z[0]
    def and_(self, a, b): return ap(self.gate['and_'], a, b)
    def or_(self, a, b): return ap(self.gate['or_'], a, b)
    def xor_(self, a, b): return ap(self.gate['xor_'], a, b)
    def var(self, j):
        r = self.vars.get(j)
        if r is None:
            r = closed(ap(self.N, self.Z[j + 1], self.O[j + 1]))
            for i in range(j - 1, -1, -1):
                r = closed(ap(self.N, r, r))
            self.vars[j] = r
        return r
    def word(self, n, w, kvars):
        """input word w of kvars: bit i is the BDD variable at level i*kvars + w (interleaved)."""
        bits = [self.var(i * kvars + w) for i in range(n)]
        return closed(L(lambda C, k: ap(k, *bits), 2))

def setup(n, kvars):
    K.reset(); ch.G[0] = BddGates(n * kvars)
    return ch.G[0]

def big(fn, *a):
    sys.setrecursionlimit(10**8); threading.stack_size(128 * 1024 * 1024)
    out = []
    t = threading.Thread(target=lambda: out.append(fn(*a))); t.start(); t.join()
    return out[0]

def check_rule(lhs, rhs, n, limit=None):
    kv = max(ch.RULES.nvars(lhs) | ch.RULES.nvars(rhs) | {0}) + 1
    g = setup(n, kv); o = ch.ops(n)
    words = [g.word(n, w, kv) for w in range(kv)]
    l = build(ch.eval_term(lhs, n, o, words)); r = build(ch.eval_term(rhs, n, o, words))
    K.LIMIT[0] = limit
    s0 = K.snapshot(); t = time.time()
    try:
        ok = K.def_eq(l, r)
    except K.OverWork:
        return None, K.diff(s0), time.time() - t
    return ok, K.diff(s0), time.time() - t
