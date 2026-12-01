# b1 model M3 (see the docstring): a pure Church-coded BDD package with its own tables.
r"""M3: a self-contained pure BDD package in Church/Scott lambda terms: quasi-reduced levelled BDDs with node ids (d-bit Church tuples),
a node store (id -> (lo,hi)), a unique table ((lo,hi) -> id) and a computed table ((op,u,w) -> id), each a persistent binary trie of
Scott pairs keyed by the key's bits (path-copying insert), all threaded through a state S = (N,U,Cm,next) in continuation-passing style.
The kernel reduces the whole check as one closed term. No kernel memo is relied on for sharing: the program does its own."""
import sys, time, math
import kern as K, church as ch, bddc
from kern import L, ap, Cn, closed, build

S0 = Cn(K.con(0))


def ite(b, x, y): return ap(b, S0, x, y)
def tup(*xs): return L(lambda C, k: ap(k, *xs), 2)
def unp(t, n, fn): return ap(t, S0, L(fn, n))


class M3:
    def __init__(self, Lv, d):
        global S0
        S0 = Cn(K.con(0))
        self.Lv, self.d = Lv, d
        T = closed(L(lambda C, t, f: t, 3)); F = closed(L(lambda C, t, f: f, 3)); self.T, self.F = T, F
        and_ = closed(L(lambda a, b, C, t, f: ap(a, C, ap(b, C, t, f), f), 5))
        or_ = closed(L(lambda a, b, C, t, f: ap(a, C, t, ap(b, C, t, f)), 5))
        xor_ = closed(L(lambda a, b, C, t, f: ap(a, C, ap(b, C, f, t), ap(b, C, t, f)), 5))
        self.gates = dict(and_=and_, or_=or_, xor_=xor_)
        PAIR = closed(L(lambda a, b, C, k: ap(k, a, b), 4)); NONE = closed(L(lambda C, s, n: n, 3)); SOME = closed(L(lambda v, C, s, n: ap(s, v), 4))
        self.PAIR, self.NONE, self.SOME = PAIR, NONE, SOME
        maxj = 2 * d + 2
        E = [NONE]; LK = [closed(L(lambda t: t, 1))]; INS = [closed(L(lambda t, v: ap(SOME, v), 2))]
        for j in range(1, maxj + 1):
            E.append(closed(ap(PAIR, E[-1], E[-1])))
            prev = LK[-1]
            LK.append(closed(L(lambda t, *bs, prev=prev: ap(prev, ap(t, S0, L(lambda l, r: ite(bs[0], r, l), 2)), *bs[1:]), 1 + j)))
            pi = INS[-1]

            def ins_body(t, *rest, pi=pi):
                bs, v = rest[:-1], rest[-1]
                return ap(t, S0, L(lambda l, r: ite(bs[0], ap(PAIR, l, ap(pi, r, *bs[1:], v)), ap(PAIR, ap(pi, l, *bs[1:], v), r)), 2))
            INS.append(closed(L(ins_body, j + 2)))
        self.E, self.LK, self.INS = E, LK, INS
        self.idc = lambda v: closed(tup(*[(T if (v >> (d - 1 - i)) & 1 else F) for i in range(d)]))

        def inc(idv):
            def body(*b):
                c = T; new = [None] * d
                for i in range(d - 1, -1, -1):
                    new[i] = ap(xor_, b[i], c); c = ap(and_, b[i], c)
                return tup(*new)
            return unp(idv, d, body)
        self.INC = closed(L(inc, 1))
        s_inc = self.INC

        def mk(S, lo, hi, k):
            return unp(S, 4, lambda N, U, Cm, nx:
                unp(lo, d, lambda *lb: unp(hi, d, lambda *hb:
                    ap(LK[2 * d], U, *lb, *hb, S0,
                       L(lambda r: ap(k, r, S), 1),
                       unp(nx, d, lambda *c: ap(k, nx, tup(
                           ap(INS[d], N, *c, ap(PAIR, lo, hi)), ap(INS[2 * d], U, *lb, *hb, nx), Cm, ap(s_inc, nx))))))))
        self.MK = closed(L(mk, 4))

        def term_level():
            return L(lambda opf, o1, o0, u, w, S, k: unp(u, d, lambda *ub: unp(w, d, lambda *wb:
                ap(k, tup(*([F] * (d - 1) + [ap(opf, ub[d - 1], wb[d - 1])])), S))), 7)
        A = [None] * (Lv + 1); A[Lv] = closed(term_level())
        MKc = self.MK
        for i in range(Lv - 1, -1, -1):
            nxt = A[i + 1]

            def body(opf, o1, o0, u, w, S, k, nxt=nxt):
                def have_children(ul, uh, wl, wh, ub, wb):
                    def after_l(rl, S1):
                        def after_h(rh, S2):
                            def after_mk(r, S3):
                                return unp(S3, 4, lambda N3, U3, Cm3, nx3: ap(k, r, tup(N3, U3, ap(INS[2 + 2 * d], Cm3, o1, o0, *ub, *wb, r), nx3)))
                            return ap(MKc, S2, rl, rh, L(after_mk, 2))
                        return ap(nxt, opf, o1, o0, uh, wh, S1, L(after_h, 2))
                    return ap(nxt, opf, o1, o0, ul, wl, S, L(after_l, 2))

                def miss(N, ub, wb):
                    return ap(LK[d], N, *ub, S0, L(lambda pu: unp(pu, 2, lambda ul, uh: ap(LK[d], N, *wb, S0, L(lambda pw: unp(pw, 2, lambda wl, wh: have_children(ul, uh, wl, wh, ub, wb)), 1), F)), 1), F)
                return unp(S, 4, lambda N, U, Cm, nx: unp(u, d, lambda *ub: unp(w, d, lambda *wb:
                    ap(LK[2 + 2 * d], Cm, o1, o0, *ub, *wb, S0, L(lambda r: ap(k, r, S), 1), miss(N, ub, wb)))))
            A[i] = closed(L(body, 7))
        self.A = A
        self.code = dict(and_=(F, F), or_=(F, T), xor_=(T, F))
        self.GATE = {op: closed(L(lambda u, w, S, k, op=op: ap(A[0], self.gates[op], *self.code[op], u, w, S, k), 4)) for op in self.gates}
        self.state0 = tup(E[d], E[2 * d], E[2 * d + 2], self.idc(2))

    def gate(self, op, S, u, w, k): return ap(self.GATE[op], u, w, S, L(lambda r, S2: k(r, S2), 2))
    def mk(self, S, lo, hi, k): return ap(self.MK, S, lo, hi, L(lambda r, S2: k(r, S2), 2))


def prog(m, lhs, rhs, n, kv):
    d, Lv = m.d, m.Lv

    def init(S, k):
        Z = [None] * (Lv + 1); O = [None] * (Lv + 1); Z[Lv] = m.idc(0); O[Lv] = m.idc(1)

        def chain(i, S, k2):
            if i < 0: return k2(S)

            def a(z, S1):
                def b(o, S2):
                    Z[i] = z; O[i] = o
                    return chain(i - 1, S2, k2)
                return m.mk(S1, O[i + 1], O[i + 1], b)
            return m.mk(S, Z[i + 1], Z[i + 1], a)

        def vars_(S, k2):
            V = {}
            need = [i * kv + w for w in range(kv) for i in range(n)]

            def go(idx, S):
                if idx == len(need): return k2(S, V)
                j = need[idx]

                def up(i, r, S):
                    if i < 0:
                        V[j] = r
                        return go(idx + 1, S)
                    return m.mk(S, r, r, lambda r2, S2: up(i - 1, r2, S2))
                return m.mk(S, Z[j + 1], O[j + 1], lambda r, S1: up(j - 1, r, S1))
            return go(0, S)
        return chain(Lv - 1, S, lambda S1: vars_(S1, lambda S2, V: k(S2, V, Z[0], O[0])))

    def circuit(S, V, Z0, O0, k):
        def carry(sub, a, b, c, x, S, k):
            if sub:
                return m.gate('xor_', S, a, O0, lambda na, S1: m.gate('and_', S1, na, b, lambda t1, S2: m.gate('xor_', S2, na, b, lambda t2, S3:
                       m.gate('and_', S3, c, t2, lambda t3, S4: m.gate('or_', S4, t1, t3, k)))))
            return m.gate('and_', S, a, b, lambda t1, S1: m.gate('and_', S1, c, x, lambda t2, S2: m.gate('or_', S2, t1, t2, k)))

        def ripple(a, b, sub, S, k):
            out = []

            def go(i, c, S):
                if i == n: return k(out, S)

                def f1(x, S1):
                    def f2(s, S2):
                        out.append(s)
                        return carry(sub, a[i], b[i], c, x, S2, lambda c2, S3: go(i + 1, c2, S3))
                    return m.gate('xor_', S1, x, c, f2)
                return m.gate('xor_', S, a[i], b[i], f1)
            return go(0, Z0, S)

        def bitw(op, a, b, S, k):
            out = []

            def go(i, S):
                if i == n: return k(out, S)

                def f(r, S1):
                    out.append(r)
                    return go(i + 1, S1)
                return m.gate(op, S, a[i], b[i], f)
            return go(0, S)

        def lt(a, b, S, k):
            def go(i, c, S):
                if i == n: return k([c] + [Z0] * (n - 1), S)
                return m.gate('xor_', S, a[i], b[i], lambda x, S1: carry(True, a[i], b[i], c, x, S1, lambda c2, S2: go(i + 1, c2, S2)))
            return go(0, Z0, S)

        def op(name, a, b, S, k):
            if name == 'add': return ripple(a, b, False, S, k)
            if name == 'sub': return ripple(a, b, True, S, k)
            if name in ('and', 'or', 'xor'): return bitw(name + '_', a, b, S, k)
            if name == 'lt': return lt(a, b, S, k)
            if name == 'shl1': return k([Z0] + a[:-1], S)
            if name == 'shr1': return k(a[1:] + [Z0], S)

        def ev(t, S, k):
            h = t[0]
            if h == 'v': return k([V[i * kv + t[1]] for i in range(n)], S)
            if h == '0': return k([Z0] * n, S)
            if h == '-1': return k([O0] * n, S)
            return ev(t[1], S, lambda a, S1: ev(t[2], S1, lambda b, S2: op(h, a, b, S2, k)))
        return ev(lhs, S, lambda a, S1: ev(rhs, S1, lambda b, S2: k(a, b)))

    def eqall(a, b):
        T = m.T
        xor_, and_ = m.gates['xor_'], m.gates['and_']
        acc = T

        def all_(xb, yb):
            r = T
            for j in range(d): r = ap(and_, r, ap(xor_, ap(xor_, xb[j], yb[j]), T))
            return r
        for i in range(n):
            one = unp(a[i], d, lambda *xb, i=i: unp(b[i], d, lambda *yb: all_(xb, yb)))
            acc = ap(and_, acc, one)
        return acc
    return init(m.state0, lambda S, V, Z0, O0: circuit(S, V, Z0, O0, lambda a, b: eqall(a, b)))


def run(lhs, rhs, n, limit=None):
    kv = max(ch.RULES.nvars(lhs) | ch.RULES.nvars(rhs) | {0}) + 1
    Lv = n * kv
    import m2
    q = m2.QR(Lv); c = m2.Cert(q)
    words = [[q.var(i * kv + w) for i in range(n)] for w in range(kv)]
    Lr = c.eval(lhs, n, kv, words); Rr = c.eval(rhs, n, kv, words)
    nodes_all = len(q.nodes)
    d = max(2, math.ceil(math.log2(nodes_all + 8)))
    K.reset(); m = M3(Lv, d)
    t0 = time.time()
    p = build(prog(m, lhs, rhs, n, kv))
    tb = time.time() - t0
    K.LIMIT[0] = limit
    s0 = K.snapshot(); t = time.time()
    Tn, Fn = build(m.T), build(m.F)
    try:
        r = K.nf_in(p)
        res = 'T' if r == Tn else ('F' if r == Fn else '?')
    except K.OverWork:
        res = 'cap'
    dd = K.diff(s0)
    return dict(res=res, equal=(Lr == Rr), ticks=dd['tick'], beta=dd['beta'], allocs=dd['nodes'], d=d, sec=time.time() - t, buildsec=tb,
                apply_entries=q.calls, qr_nodes=len(q.nodes) - 2, gate_calls=len(c.calls))


if __name__ == '__main__':
    rules = {nm: (l, r) for nm, l, r in ch.RULES.load_rules()}
    rules['NEG_add_xor'] = (ch.RULES.parse('add(x, y)'), ch.RULES.parse('xor(x, y)'))
    lim = int(float(sys.argv[3]))
    print('rule n d res equal ticks beta allocs | apply_entries qr_nodes gate_calls | ticks/apply ticks/qrnode sec')
    for nm in sys.argv[2].split(','):
        for n in [int(x) for x in sys.argv[1].split(',')]:
            r = bddc.big(run, *rules[nm], n, lim)
            print(nm, n, r['d'], r['res'], r['equal'], r['ticks'], r['beta'], r['allocs'], '|', r['apply_entries'], r['qr_nodes'], r['gate_calls'], '|',
                  round(r['ticks'] / r['apply_entries'], 1), round(r['ticks'] / r['qr_nodes'], 1), round(r['sec'], 1), flush=True)
