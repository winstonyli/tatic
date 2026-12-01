"""Church circuits as in crates/tatic-wasm/src/encoding/gates.rs, as untyped ASTs for kern.py, parameterised by a gate set
(Bool gates for the current approach, BDD gates for the reflected checker)."""
import kern as K
from kern import L, Ap, ap, Cn, closed, build, V
import importlib.util, os

def memo(key, fn):
    full = (K.GEN[0], key)
    r = _cache.get(full)
    if r is None:
        r = fn(); _cache[full] = r
    return r
_cache = {}

class BoolGates:
    name = 'bool'
    def T(self): return memo('T', lambda: closed(L(lambda C, t, f: t, 3)))
    def F(self): return memo('F', lambda: closed(L(lambda C, t, f: f, 3)))
    def and_(self, a, b): return ap(memo('and', lambda: closed(L(lambda a, b, C, t, f: ap(a, C, ap(b, C, t, f), f), 5))), a, b)
    def or_(self, a, b): return ap(memo('or', lambda: closed(L(lambda a, b, C, t, f: ap(a, C, t, ap(b, C, t, f)), 5))), a, b)
    def xor_(self, a, b): return ap(memo('xor', lambda: closed(L(lambda a, b, C, t, f: ap(a, C, ap(b, C, f, t), ap(b, C, t, f)), 5))), a, b)

G = [BoolGates()]

def carry_fn(sub, a, b, c, x):
    g = G[0]
    if sub:
        na = g.xor_(a, g.T())
        return g.or_(g.and_(na, b), g.and_(c, g.xor_(na, b)))
    return g.or_(g.and_(a, b), g.and_(c, x))

def two_arg(n, outs):
    """\a b C k. a C (\a0..a(n-1). b C (\b0..b(n-1). k outs...))"""
    def mk(a, b, C, k):
        abits = [V() for _ in range(n)]; bbits = [V() for _ in range(n)]
        body = ap(k, *outs(abits, bbits))
        for v in reversed(bbits): body = K.Lm(v, body)
        inner = ap(b, C, body)
        for v in reversed(abits): inner = K.Lm(v, inner)
        return ap(a, C, inner)
    return L(mk, 4)

def ripple_outs(n, sub):
    def outs(a, b):
        g = G[0]
        carry = g.F(); sums = []
        for i in range(n):
            x = g.xor_(a[i], b[i])
            sums.append(g.xor_(x, carry))
            carry = carry_fn(sub, a[i], b[i], carry, x)
        return sums
    return outs

def add_c(n): return memo(('add', n, G[0].name), lambda: closed(two_arg(n, ripple_outs(n, False))))
def sub_c(n): return memo(('sub', n, G[0].name), lambda: closed(two_arg(n, ripple_outs(n, True))))
def bitwise_c(n, nm):
    return memo((nm, n, G[0].name), lambda: closed(two_arg(n, lambda a, b: [getattr(G[0], nm + '_')(a[i], b[i]) for i in range(n)])))
def lt_c(n):
    def outs(a, b):
        g = G[0]; carry = g.F()
        for i in range(n):
            carry = carry_fn(True, a[i], b[i], carry, g.xor_(a[i], b[i]))
        return [carry] + [g.F()] * (n - 1)
    return memo(('lt', n, G[0].name), lambda: closed(two_arg(n, outs)))
def shl1_c(n): return memo(('shl1', n, G[0].name), lambda: closed(two_arg(n, lambda a, b: [G[0].F()] + a[:-1])))
def shr1_c(n): return memo(('shr1', n, G[0].name), lambda: closed(two_arg(n, lambda a, b: a[1:] + [G[0].F()])))

def lit(n, v):
    g = G[0]
    return L(lambda C, k: ap(k, *[(g.T() if (v >> i) & 1 else g.F()) for i in range(n)]), 2)

def ops(n):
    return dict(add=add_c(n), and_=bitwise_c(n, 'and'), or_=bitwise_c(n, 'or'), xor=bitwise_c(n, 'xor'),
                sub=sub_c(n), lt=lt_c(n), shl1=shl1_c(n), shr1=shr1_c(n))
OPNAME = dict(add='add', **{'and': 'and_', 'or': 'or_', 'xor': 'xor'}, sub='sub', lt='lt', shl1='shl1', shr1='shr1')

def eval_term(t, n, o, vals):
    h = t[0]
    if h == 'v': return vals[t[1]]
    if h == '0': return lit(n, 0)
    if h == '-1': return lit(n, (1 << n) - 1)
    return ap(o[OPNAME[h]], eval_term(t[1], n, o, vals), eval_term(t[2], n, o, vals))

def load_rules_mod():
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'rules_bdd.py')
    spec = importlib.util.spec_from_file_location('rules_bdd', p)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
RULES = load_rules_mod()

def refl_check(lhs, rhs, n):
    """Kernel work for def_eq of the two Bool Church circuits over loose context vars x,y,.. (fresh kernel)."""
    K.reset(); G[0] = BoolGates()
    k = max(RULES.nvars(lhs) | RULES.nvars(rhs) | {0}) + 1
    ctx = [V() for _ in range(k)]
    o = ops(n)
    l = build(eval_term(lhs, n, o, ctx), ctx); r = build(eval_term(rhs, n, o, ctx), ctx)
    s0 = K.snapshot()
    ok = K.def_eq(l, r)
    return ok, K.diff(s0)

def nf_cost(t, n):
    """Kernel work to normalise one side alone (Bool circuits, loose vars)."""
    K.reset(); G[0] = BoolGates()
    k = max(RULES.nvars(t) | {0}) + 1
    ctx = [V() for _ in range(k)]
    o = ops(n)
    l = build(eval_term(t, n, o, ctx), ctx)
    s0 = K.snapshot()
    r = K.nf_in(l)
    return K.size_dag(r), K.diff(s0)
