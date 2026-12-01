"""M2: ideal-sharing lower bound. The BDD intermediate results are supplied as canonical literal terms (a certificate);
the kernel only CHECKS each gate application  A_0 op u w == r  by conversion, with u, w, r canonical (so the kernel's
node-keyed whnf memo is a computed table over canonical pairs). Phase 1 (oracle) is a Python quasi-reduced BDD manager, not
counted. Phase 2 interns the literals, clears all memos, then runs the checks in order in one region, counting kernel work."""
import sys, time
import kern as K, church as ch, bddc
from kern import L, ap, Cn, closed, build, lam, app, var
import bddsize

class QR:
    def __init__(s, Lv):
        s.Lv = Lv; s.nodes = [None, None]; s.uniq = {}; s.memo = {}; s.calls = 0
        s.Z = [0] * (Lv + 1); s.O = [1] * (Lv + 1)
        for i in range(Lv - 1, -1, -1):
            s.Z[i] = s.mk(s.Z[i + 1], s.Z[i + 1]); s.O[i] = s.mk(s.O[i + 1], s.O[i + 1])
        s.vars = {}
    def mk(s, lo, hi):
        r = s.uniq.get((lo, hi))
        if r is None:
            r = len(s.nodes); s.nodes.append((lo, hi)); s.uniq[(lo, hi)] = r
        return r
    def var(s, j):
        r = s.vars.get(j)
        if r is None:
            r = s.mk(s.Z[j + 1], s.O[j + 1])
            for i in range(j - 1, -1, -1): r = s.mk(r, r)
            s.vars[j] = r
        return r
    def apply(s, op, u, w, level=0):
        key = (op, u, w)
        r = s.memo.get(key)
        if r is not None: return r
        if level == s.Lv:
            a, b = u, w
            r = {'and_': a & b, 'or_': a | b, 'xor_': a ^ b}[op]
        else:
            ul, uh = s.nodes[u]; wl, wh = s.nodes[w]
            r = s.mk(s.apply(op, ul, wl, level + 1), s.apply(op, uh, wh, level + 1))
        s.memo[key] = r; s.calls += 1
        return r

class Cert:
    """Python-level evaluator of the Church circuits over QR bits, recording each distinct top-level gate call."""
    def __init__(s, q):
        s.q = q; s.calls = []; s.seen = {}
    def gate(s, op, u, w):
        key = (op, u, w); r = s.seen.get(key)
        if r is None:
            r = s.q.apply(op, u, w); s.seen[key] = r; s.calls.append((op, u, w, r))
        return r
    def carry(s, sub, a, b, c, x):
        if sub:
            na = s.gate('xor_', a, s.q.O[0])
            return s.gate('or_', s.gate('and_', na, b), s.gate('and_', c, s.gate('xor_', na, b)))
        return s.gate('or_', s.gate('and_', a, b), s.gate('and_', c, x))
    def ripple(s, a, b, sub):
        c = s.q.Z[0]; out = []
        for i in range(len(a)):
            x = s.gate('xor_', a[i], b[i]); out.append(s.gate('xor_', x, c)); c = s.carry(sub, a[i], b[i], c, x)
        return out
    def op(s, name, a, b):
        n = len(a)
        if name == 'add': return s.ripple(a, b, False)
        if name == 'sub': return s.ripple(a, b, True)
        if name in ('and', 'or', 'xor'): return [s.gate(name + '_', a[i], b[i]) for i in range(n)]
        if name == 'lt':
            c = s.q.Z[0]
            for i in range(n): c = s.carry(True, a[i], b[i], c, s.gate('xor_', a[i], b[i]))
            return [c] + [s.q.Z[0]] * (n - 1)
        if name == 'shl1': return [s.q.Z[0]] + a[:-1]
        if name == 'shr1': return a[1:] + [s.q.Z[0]]
    def eval(s, t, n, kv, words):
        h = t[0]
        if h == 'v': return words[t[1]]
        if h == '0': return [s.q.Z[0]] * n
        if h == '-1': return [s.q.O[0]] * n
        return s.op(h, s.eval(t[1], n, kv, words), s.eval(t[2], n, kv, words))

def run(lhs, rhs, n):
    kv = max(ch.RULES.nvars(lhs) | ch.RULES.nvars(rhs) | {0}) + 1
    Lv = n * kv
    q = QR(Lv); c = Cert(q)
    words = [[q.var(i * kv + w) for i in range(n)] for w in range(kv)]
    Lr = c.eval(lhs, n, kv, words); Rr = c.eval(rhs, n, kv, words)
    equal = (Lr == Rr)
    # phase 2: kernel
    K.reset(); g = bddc.BddGates(Lv); ch.G[0] = g
    TL = K.mk(K.LAM, K.mk(K.LAM, K.mk(K.LAM, K.var(1)))); FL = K.mk(K.LAM, K.mk(K.LAM, K.mk(K.LAM, K.var(0))))
    lit = {0: FL, 1: TL}
    def literal(i):
        r = lit.get(i)
        if r is None:
            lo, hi = q.nodes[i]; r = lit[i] = K.lam(K.lam(K.app(K.app(K.var(0), literal(lo)), literal(hi))))
        return r
    st = []
    for i in range(len(q.nodes)): literal(i)  # intern all literals (cost: interning only, not kernel work)
    checks = []
    for op, u, w, r in c.calls:
        checks.append((K.app(K.app(g.gate[op].id, literal(u)), literal(w)), literal(r)))
    for d in (K.WHNF, K.HNF, K.NF, K.INST, K.SHIFT, K.SPINE, K.USES, K.ARGS): d.clear()
    s0 = K.snapshot(); t = time.time(); ok = True
    for a, b in checks:
        ok = K.def_eq(a, b) and ok
    d = K.diff(s0)
    return dict(ok=ok, equal=equal, ticks=d['tick'], beta=d['beta'], gate_calls=len(c.calls), qr_nodes=len(q.nodes) - 2,
                apply_entries=q.calls, sec=time.time() - t, qr_final=bddsize.sizes(lhs, rhs, n)['qr_both'])

if __name__ == '__main__':
    rules = {nm: (l, r) for nm, l, r in ch.RULES.load_rules()}
    print('rule n eq kernel_ok ticks beta | gate_calls apply_entries qr_nodes_total qr_final | ticks/apply ticks/qrnode ratio sec')
    for nm in sys.argv[2].split(','):
        prev = None
        for n in [int(x) for x in sys.argv[1].split(',')]:
            r = bddc.big(run, *rules[nm], n)
            ratio = r['ticks'] / prev if prev else 0
            print(nm, n, r['equal'], r['ok'], r['ticks'], r['beta'], '|', r['gate_calls'], r['apply_entries'], r['qr_nodes'], r['qr_final'], '|',
                  round(r['ticks'] / r['apply_entries'], 1), round(r['ticks'] / r['qr_nodes'], 1), round(ratio, 2), round(r['sec'], 1), flush=True)
            prev = r['ticks']
