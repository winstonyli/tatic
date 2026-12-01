"""y2 cost probe: per-output-bit ROBDDs of the 54 shipped church-bv rules (throwaway, read-only on the repo).
Usage: python -P rules_bdd.py [widths comma list] < /dev/null
Semantics from crates/church-bv/src/rewrite/term.rs OP_INFO: add/sub wrap mod 2^n, and/or/xor bitwise,
lt = unsigned x<y as a 0/1 word (bit 0), shl1 = x<<1 masked (2nd operand ignored), shr1 = x>>1, 0 and -1 constants."""
import re, sys, time

sys.setrecursionlimit(100000)
REPO = r"C:\Users\Winston Li\Documents\GitHub\tatic\crates\church-bv\src\rewrite\rules.rs"


class Blowup(Exception):
    pass


class Mgr:
    def __init__(self, limit=1_500_000, tlimit=60.0):
        self.var = [10**9, 10**9]
        self.lo = [0, 1]
        self.hi = [0, 1]
        self.uniq = {}
        self.memo = {}
        self.limit = limit
        self.t0 = time.time()
        self.tlimit = tlimit

    def mk(self, v, lo, hi):
        if lo == hi:
            return lo
        k = (v, lo, hi)
        r = self.uniq.get(k)
        if r is None:
            if len(self.var) > self.limit or time.time() - self.t0 > self.tlimit:
                raise Blowup()
            r = len(self.var)
            self.var.append(v)
            self.lo.append(lo)
            self.hi.append(hi)
            self.uniq[k] = r
        return r

    def ithvar(self, v):
        return self.mk(v, 0, 1)

    def ite(self, f, g, h):
        if f == 1: return g
        if f == 0: return h
        if g == h: return g
        if g == 1 and h == 0: return f
        k = (f, g, h)
        r = self.memo.get(k)
        if r is not None:
            return r
        var = self.var
        v = min(var[f], var[g], var[h])
        def cof(x, b):
            if var[x] == v:
                return self.hi[x] if b else self.lo[x]
            return x
        r = self.mk(v, self.ite(cof(f, 0), cof(g, 0), cof(h, 0)), self.ite(cof(f, 1), cof(g, 1), cof(h, 1)))
        self.memo[k] = r
        return r

    def not_(self, f): return self.ite(f, 0, 1)
    def and_(self, f, g): return self.ite(f, g, 0)
    def or_(self, f, g): return self.ite(f, 1, g)
    def xor(self, f, g): return self.ite(f, self.not_(g), g)

    def size(self, roots):
        seen = set()
        st = list(roots)
        while st:
            x = st.pop()
            if x < 2 or x in seen:
                continue
            seen.add(x)
            st.append(self.lo[x]); st.append(self.hi[x])
        return len(seen)


# terms: ('v',i) | ('0',) | ('-1',) | (op, a, b)
def parse(s):
    pos = [0]
    def go():
        m = re.compile(r"[A-Za-z0-9\-]+").match(s, pos[0])
        name = m.group(0); pos[0] = m.end()
        if pos[0] < len(s) and s[pos[0]] == "(":
            pos[0] += 1
            a = go(); assert s[pos[0]:pos[0] + 2] == ", "; pos[0] += 2
            b = go(); assert s[pos[0]] == ")"; pos[0] += 1
            return (name, a, b)
        if name == "0": return ("0",)
        if name == "-1": return ("-1",)
        return ("v", "xyzuvwpq".index(name))
    t = go(); assert pos[0] == len(s), s
    return t


def shl_depth(t):
    """(longest chain of shl1 directly nested in shl1, max number of shl1 on a root-to-leaf path)"""
    if t[0] in ("v", "0", "-1"): return (0, 0)
    d = [shl_depth(c) for c in t[1:]]
    chain = max(x[0] for x in d); tot = max(x[1] for x in d)
    if t[0] == "shl1":
        c = 1 + (shl_depth(t[1])[0] if t[1][0] == "shl1" else 0)
        return (max(chain, c), tot + 1)
    return (chain, tot)


def nvars(t):
    if t[0] == "v": return {t[1]}
    if t[0] in ("0", "-1"): return set()
    return nvars(t[1]) | nvars(t[2])


def tree_dag(t):
    seen = set()
    def go(x):
        if x in seen: return
        seen.add(x)
        if x[0] not in ("v", "0", "-1"):
            go(x[1]); go(x[2])
    go(t)
    return len(seen)


def evalt(m, t, n, k, order, cache):
    """n BDD nodes, bit 0 = LSB. k = number of variable words. 'il' = bit-major order x0,y0,x1,y1..; 'cat' = word-major."""
    if t in cache: return cache[t]
    h = t[0]
    if h == "v":
        i = t[1]
        r = [m.ithvar(j * k + i if order == "il" else i * n + j) for j in range(n)]
    elif h == "0": r = [0] * n
    elif h == "-1": r = [1] * n
    else:
        a = evalt(m, t[1], n, k, order, cache)
        b = evalt(m, t[2], n, k, order, cache)
        if h == "and": r = [m.and_(x, y) for x, y in zip(a, b)]
        elif h == "or": r = [m.or_(x, y) for x, y in zip(a, b)]
        elif h == "xor": r = [m.xor(x, y) for x, y in zip(a, b)]
        elif h in ("add", "sub"):
            c = 0 if h == "add" else 1; r = []
            for x, y in zip(a, b):
                if h == "sub": y = m.not_(y)
                p = m.xor(x, y)
                r.append(m.xor(p, c))
                c = m.or_(m.and_(x, y), m.and_(p, c))
        elif h == "lt":  # unsigned a<b, LSB-first
            lt = 0
            for x, y in zip(a, b):
                lt = m.or_(m.and_(m.not_(x), y), m.and_(m.not_(m.xor(x, y)), lt))
            r = [lt] + [0] * (n - 1)
        elif h == "shl1": r = [0] + a[:-1]
        elif h == "shr1": r = a[1:] + [0]
        else: raise ValueError(h)
    cache[t] = r
    return r


BUILTIN = """shl1(add(x, y), 0) -> add(shl1(x, 0), shl1(y, 0))
shl1(sub(x, y), 0) -> sub(shl1(x, 0), shl1(y, 0))
shl1(and(x, y), 0) -> and(shl1(x, 0), shl1(y, 0))
shl1(or(x, y), 0) -> or(shl1(x, 0), shl1(y, 0))
shl1(xor(x, y), 0) -> xor(shl1(x, 0), shl1(y, 0))
sub(-1, x) -> xor(x, -1)
lt(x, x) -> lt(-1, -1)
lt(x, 0) -> lt(-1, -1)
lt(-1, x) -> lt(-1, -1)
shr1(0, 0) -> 0
shr1(and(x, y), 0) -> and(shr1(x, 0), shr1(y, 0))
shr1(or(x, y), 0) -> or(shr1(x, 0), shr1(y, 0))
shr1(xor(x, y), 0) -> xor(shr1(x, 0), shr1(y, 0))
shl1(0, 0) -> 0
add(x, x) -> shl1(x, 0)
add(x, add(x, y)) -> add(shl1(x, 0), y)
sub(add(x, y), y) -> x
sub(add(x, y), x) -> y
sub(add(x, y), add(z, u)) -> add(sub(x, z), sub(y, u))"""
BUILTIN_NAMES = ["shldist", "shldistsub", "shldistand", "shldistor", "shldistxor", "subnot", "ltself", "ltzero", "ltmax",
                 "shrzero", "shrdistand", "shrdistor", "shrdistxor", "shlzero", "double", "doublechain", "cancelr", "cancell", "subdist"]


def load_rules():
    src = open(REPO, encoding="utf8").read()
    blk = src[src.index("pub const PROMOTED"):]
    blk = blk[:blk.index("];")]
    prom = re.findall(r'\("([^"]+)", "([^"]+)"\)', blk)
    rules = []
    for nm, line in zip(BUILTIN_NAMES, BUILTIN.split("\n")):
        l, r = line.split(" -> ")
        rules.append((nm, parse(l), parse(r)))
    for i, (l, r) in enumerate(prom):
        rules.append((f"p{i:02d}", parse(l), parse(r)))
    return rules


def run(lhs, rhs, n, order, limit=1_500_000, tlimit=60.0):
    k = max(nvars(lhs) | nvars(rhs) | {0}) + 1
    m = Mgr(limit, tlimit)
    t0 = time.time()
    try:
        cache = {}
        L = evalt(m, lhs, n, k, order, cache)
        R = evalt(m, rhs, n, k, order, cache)
    except Blowup:
        return dict(ok=None, nl=None, nr=None, tot=len(m.var) - 2, dt=time.time() - t0, blow=True)
    return dict(ok=(L == R), nl=m.size(L), nr=m.size(R), tot=len(m.var) - 2, dt=time.time() - t0, blow=False)


def fmt(r):
    if r["blow"]: return "BLOWUP"
    return "%s %d/%d" % ("=" if r["ok"] else "!=", r["nl"], r["nr"])


if __name__ == "__main__":
    widths = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [4, 8, 16, 32]
    rules = load_rules()
    assert len(rules) == 54, len(rules)
    ctrl = [("NEG add/xor", parse("add(x, y)"), parse("xor(x, y)")),
            ("NEG sub swap", parse("sub(x, y)"), parse("sub(y, x)")),
            ("NEG lt swap", parse("lt(x, y)"), parse("lt(y, x)")),
            ("NEG shl.shr", parse("shl1(shr1(x, 0), 0)"), parse("x"))]
    print("rule | shlchain/shltotal dag(l+r) | per width: il(interleaved) | cat(concatenated), cells '=/!= nodesL/nodesR time'")
    totals = {}
    for nm, l, r in ctrl + rules:
        sd = shl_depth(l); sd2 = shl_depth(r)
        cells = []
        for n in widths:
            a = run(l, r, n, "il"); b = run(l, r, n, "cat")
            cells.append(f"n={n} {fmt(a)} {a['dt']:.2f}s | {fmt(b)} {b['dt']:.2f}s")
            totals.setdefault((n, "il"), []).append((nm, a)); totals.setdefault((n, "cat"), []).append((nm, b))
        print(f"{nm} | {max(sd[0], sd2[0])}/{max(sd[1], sd2[1])} {tree_dag(l)}+{tree_dag(r)} | " + " | ".join(cells), flush=True)
    print("\nSUMMARY (54 rules; negative controls excluded)")
    for (n, o), lst in sorted(totals.items()):
        lst = [x for x in lst if not x[0].startswith("NEG")]
        eq = sum(1 for _, r in lst if r["ok"]); ne = sum(1 for _, r in lst if r["ok"] is False); bl = sum(1 for _, r in lst if r["blow"])
        mx = max(((r["nl"] + r["nr"], nm) for nm, r in lst if not r["blow"]), default=(0, ""))
        tt = sum(r["dt"] for _, r in lst)
        print(f"n={n} {o}: equal={eq} unequal={ne} blowup={bl} max(nl+nr)={mx} total time {tt:.1f}s")
