"""b1 model of crates/tatic-kernel reduce.rs / hc.rs / subst.rs (untyped; Lam domains dropped).
Faithful in structure: hash-consed de Bruijn nodes; whnf/hnf/nf/inst/shift/spine memos keyed by node id, never
cleared inside one run (one region); eager multi-argument instantiate (instantiate_n); lazy normal-order whnf with
beta_spine and closed_prefix_spine/hnf_rc exactly as in reduce.rs. `tick` is the kernel's work counter, incremented
at the same places (shift_unchecked, inst_rec, whnf_step, nf_whnf, conv_whnf). Not modelled: infer/check, Pi/Id/J/Sigma,
Lam domain annotations, the `shared` test on inst memo (we memoise every non-low node).
"""
import sys

VAR, LAM, APP, CON = 0, 1, 2, 3

KIND = []; A = []; B = []; LOOSE = []; HEIGHT = []
INTERN = {}
WHNF = {}; HNF = {}; NF = {}; INST = {}; SHIFT = {}; SPINE = {}; USES = {}; ARGS = {}
EQUAL = set()
CNT = dict(tick=0, whnf=0, inst=0, shift=0, nf=0, conv=0, beta=0, whnf_calls=0)
LIMIT = [None]
GEN = [0]


class OverWork(Exception):
    pass


def reset():
    GEN[0] += 1
    for l in (KIND, A, B, LOOSE, HEIGHT):
        l.clear()
    for d in (INTERN, WHNF, HNF, NF, INST, SHIFT, SPINE, USES, ARGS):
        d.clear()
    EQUAL.clear()
    for k in CNT:
        CNT[k] = 0
    LIMIT[0] = None


NODE_CAP = [20_000_000]

def mk(kind, a, b=0):
    key = (kind, a, b)
    r = INTERN.get(key)
    if r is not None:
        return r
    r = len(KIND)
    if r > NODE_CAP[0]:
        raise MemoryError("node cap")
    INTERN[key] = r
    KIND.append(kind); A.append(a); B.append(b)
    if kind == VAR:
        LOOSE.append(a + 1); HEIGHT.append(0)
    elif kind == LAM:
        l = LOOSE[a] - 1
        LOOSE.append(l if l > 0 else 0); HEIGHT.append(1 + HEIGHT[a])
    elif kind == APP:
        LOOSE.append(max(LOOSE[a], LOOSE[b])); HEIGHT.append(1 + max(HEIGHT[a], HEIGHT[b]))
    else:
        LOOSE.append(0); HEIGHT.append(0)
    return r


def var(k): return mk(VAR, k)
def lam(b): return mk(LAM, b)
def app(f, a): return mk(APP, f, a)
def con(i): return mk(CON, i)


def nalloc(): return len(KIND)


def tick(which):
    CNT['tick'] += 1
    CNT[which] += 1
    if LIMIT[0] is not None and CNT['tick'] > LIMIT[0]:
        raise OverWork()


# ---- shift / instantiate -------------------------------------------------
def shift_in(e, cutoff, amount):
    if amount == 0 or LOOSE[e] <= cutoff:
        return e
    return shift_unchecked(e, cutoff, amount)


def shift_unchecked(e, cutoff, amount):
    tick('shift')
    k = KIND[e]
    if k == VAR:
        return var(A[e] + amount) if A[e] >= cutoff else e
    if k == LAM:
        return lam(shift_child(A[e], cutoff + 1, amount))
    if k == APP:
        return app(shift_child(A[e], cutoff, amount), shift_child(B[e], cutoff, amount))
    return e


def shift_child(x, cutoff, amount):
    if LOOSE[x] <= cutoff:
        return x
    key = (x, cutoff, amount)
    r = SHIFT.get(key)
    if r is None:
        r = shift_unchecked(x, cutoff, amount)
        SHIFT[key] = r
    return r


def uses(x, d, m):
    if LOOSE[x] <= d:
        return False
    k = KIND[x]
    if k == VAR:
        return A[x] < d + m
    key = (x, d, m)
    r = USES.get(key)
    if r is None:
        if k == LAM:
            r = uses(A[x], d + 1, m)
        else:
            r = uses(A[x], d, m) or uses(B[x], d, m)
        USES[key] = r
    return r


def args_id(args):
    key = tuple(args)
    r = ARGS.get(key)
    if r is None:
        r = len(ARGS); ARGS[key] = r
    return r


def instantiate_n(e, args, d):
    if LOOSE[e] <= d:
        return e
    aid = args_id(args)
    key = (e, d, aid)
    r = INST.get(key)
    if r is not None:
        return r
    r = inst_rec(e, args, d, aid)
    INST[key] = r
    return r


def inst_rec(e, args, d, aid):
    tick('inst')
    m = len(args)
    k = KIND[e]
    if k == VAR:
        v = A[e]
        if v >= d + m:
            return var(v - m)
        if v >= d:
            return shift_in(args[m - 1 - (v - d)], 0, d)
        return e
    if k == CON:
        return e

    def go(x, dd):
        if LOOSE[x] <= dd:
            return x
        if not uses(x, dd, m):
            return shift_child(x, dd + m, -m)
        if HEIGHT[x] > 2:
            key = (x, dd, aid)
            r = INST.get(key)
            if r is not None:
                return r
            r = inst_rec(x, args, dd, aid)
            INST[key] = r
            return r
        return inst_rec(x, args, dd, aid)
    if k == LAM:
        return lam(go(A[e], d + 1))
    return app(go(A[e], d), go(B[e], d))


def subst_top(body, a):
    return instantiate_n(body, [a], 0)


# ---- reduction ------------------------------------------------------------
def spine(e):
    """(head, longest proper closed prefix or None) of an application."""
    if KIND[e] != APP:
        return (e, None)
    f = A[e]
    closed = f if LOOSE[f] == 0 else None
    if KIND[f] != APP:
        return (f, closed)
    hit = SPINE.get(e)
    if hit is not None:
        return hit
    head, below = spine(f)
    info = (head, closed if closed is not None else below)
    SPINE[e] = info
    return info


def whnf_in(e):
    if KIND[e] != APP:
        return e
    hit = WHNF.get(e)
    if hit is not None:
        return hit
    CNT['whnf_calls'] += 1
    r = whnf_step(e)
    if r is None:
        r = e
    WHNF[e] = r
    return r


def collect_args(e):
    args = []
    s = e
    while KIND[s] == APP:
        args.append(B[s]); s = A[s]
    args.reverse()
    return args


def beta_spine(e, head):
    wh = whnf_in(head)
    if KIND[wh] != LAM:
        return None
    args = collect_args(e)
    body = A[wh]
    taken = 1
    while taken < len(args) and KIND[body] == LAM:
        body = A[body]; taken += 1
    CNT['beta'] += taken
    r = instantiate_n(body, args[:taken], 0)
    for a in args[taken:]:
        r = app(r, a)
    return whnf_in(r)


def closed_prefix_spine(e, p):
    body = hnf_rc(p)
    if KIND[body] != LAM:
        return None
    args = []
    rest = e
    while KIND[rest] == APP:
        args.append(B[rest])
        if A[rest] == p:
            break
        rest = A[rest]
    args.reverse()
    taken = 0
    while taken < len(args) and KIND[body] == LAM:
        body = A[body]; taken += 1
    if taken == 0:
        return None
    CNT['beta'] += taken
    r = instantiate_n(body, args[:taken], 0)
    for a in args[taken:]:
        r = app(r, a)
    return whnf_in(r)


def hnf_rc(p):
    hit = HNF.get(p)
    if hit is not None:
        return hit
    if KIND[p] == APP:
        f, a = A[p], B[p]
        hf = hnf_rc(f)
        if KIND[hf] == LAM:
            CNT['beta'] += 1
            x = subst_top(A[hf], a)
            w = whnf_step(x)
            if w is None:
                w = x
            r = under_lams(w)
        elif hf == f:
            r = p
        else:
            r = app(hf, a)
    else:
        r = under_lams(whnf_in(p))
    HNF[p] = r
    return r


def under_lams(w):
    if KIND[w] != LAM:
        return w
    b = A[w]
    wb = whnf_step(b)
    if wb is None:
        wb = b
    nb = under_lams(wb)
    return w if nb == b else lam(nb)


def whnf_step(e):
    tick('whnf')
    k = KIND[e]
    if k != APP:
        return None
    f, a = A[e], B[e]
    closed = f if LOOSE[f] == 0 else spine(f)[1]
    if closed is not None:
        r = closed_prefix_spine(e, closed)
        if r is not None:
            return r
    if KIND[f] == APP:
        r = beta_spine(e, spine(f)[0])
        if r is not None:
            return r
    wf = whnf_in(f)
    if KIND[wf] == LAM:
        CNT['beta'] += 1
        r = subst_top(A[wf], a)
        return whnf_in(r)
    if wf != f:
        return app(wf, a)
    return None


def nf_in(e):
    hit = NF.get(e)
    if hit is not None:
        return hit
    w = whnf_in(e)
    tick('nf')
    k = KIND[w]
    if k == LAM:
        r = lam(nf_in(A[w]))
    elif k == APP:
        r = app(nf_in(A[w]), nf_in(B[w]))
    else:
        r = w
    NF[e] = r
    return r


def conv(a, b):
    if a == b:
        return True
    pair = (a, b)
    if pair in EQUAL:
        return True
    x, y = whnf_in(a), whnf_in(b)
    tick('conv')
    if x == y:
        eq = True
    else:
        kx, ky = KIND[x], KIND[y]
        if kx != ky:
            eq = False
        elif kx == VAR or kx == CON:
            eq = A[x] == A[y]
        elif kx == LAM:
            eq = conv(A[x], A[y])
        else:
            eq = conv(A[x], A[y]) and conv(B[x], B[y])
    if eq:
        EQUAL.add(pair)
    return eq


def def_eq(a, b):
    EQUAL.clear()
    return conv(a, b)


def snapshot():
    return dict(CNT, nodes=nalloc())


def diff(s0):
    s1 = snapshot()
    return {k: s1[k] - s0[k] for k in s1}


def size_dag(e, seen=None):
    seen = set() if seen is None else seen
    st = [e]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        if KIND[x] == LAM:
            st.append(A[x])
        elif KIND[x] == APP:
            st.append(A[x]); st.append(B[x])
    return len(seen)


# ---- builders: named-variable AST -> interned de Bruijn -------------------
class V:
    __slots__ = ('uid',)
    n = 0
    def __init__(self):
        V.n += 1; self.uid = V.n


class Lm:
    __slots__ = ('v', 'body')
    def __init__(self, v, body): self.v = v; self.body = body


class Ap:
    __slots__ = ('f', 'x')
    def __init__(self, f, x): self.f = f; self.x = x


class Cn:  # an already-interned CLOSED term
    __slots__ = ('id',)
    def __init__(self, i): self.id = i


def L(fn, n=1):
    """HOAS lambda of n arguments: L(lambda a, b: body)."""
    vs = [V() for _ in range(n)]
    body = fn(*vs)
    for v in reversed(vs):
        body = Lm(v, body)
    return body


def Ls(fn):
    import inspect
    return L(fn, len(inspect.signature(fn).parameters))


def ap(f, *xs):
    for x in xs:
        f = Ap(f, x)
    return f


def build(ast, ctx=()):
    """Intern `ast`; `ctx` lists the V objects of an outer context, outermost first (they become loose Vars)."""
    levels = {v.uid: i for i, v in enumerate(ctx)}
    memo = {}
    sys.setrecursionlimit(10**7)

    def go(t, depth):
        key = (id(t), depth)
        r = memo.get(key)
        if r is not None:
            return r
        if isinstance(t, V):
            r = var(depth - 1 - levels[t.uid])
        elif isinstance(t, Lm):
            levels[t.v.uid] = depth
            r = lam(go(t.body, depth + 1))
        elif isinstance(t, Ap):
            r = app(go(t.f, depth), go(t.x, depth))
        elif isinstance(t, Cn):
            assert LOOSE[t.id] == 0
            r = t.id
        else:
            raise TypeError(t)
        memo[key] = r
        return r
    return go(ast, len(ctx))


def closed(ast):
    return Cn(build(ast))
