"""wc: shared loader for the n2n3 analysis (spike freach3, 2026-12-04). load_pos(run) reads <run>/pos.tsv, written by the
gate's TATIC_WORK_POS (S: per-position structure; G: verdict; P: work by position, phase, sub-phase, kernel worker;
I: per-position counters) into {hash: Term}. Position -1 is work outside any position. Pure python, no numpy; no stdin."""
import os, re, math, collections, sys

R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")
PHASES = "other clos src stmt stmt_real prove_glue proof_open prove_real sim check sim_whnf sim_eq".split()
SUBS = "none lift at bm bs".split()
KINDS = "infer whnf nf conv shift inst".split()
INFO = ("wh_calls wh_in_dag wh_in_max at_calls at_d real_stmt real_prove lift_calls lift_used lift_l lift_e_tree lift_e_dag bm_dag bm_tree "
        "bs_dag bs_tree bm0_dag bm0_tree picks depth sim_steps deq_calls open_calls x23").split()
SAT = 2 ** 64 - 1


class Term:
    def __init__(s, h):
        s.h, s.kind, s.S, s.P, s.I = h, None, {}, collections.defaultdict(lambda: [0] * 6), {}

    def npos(s):
        return len(s.S)

    def work(s, phase=None, sub=None, kinds=None, pos=None):
        """Work summed over the rows matching the filters (phase/sub: names or None; kinds: list of names or None; pos: int)."""
        ks = range(6) if kinds is None else [KINDS.index(k) for k in kinds]
        t = 0
        for (p, ph, sb), v in s.P.items():
            if (pos is None or p == pos) and (phase is None or ph == phase) and (sub is None or sb == sub):
                t += sum(v[i] for i in ks)
        return t

    def info(s, pos, name):
        r = s.I.get(pos)
        return r[INFO.index(name)] if r else 0

    def reach(s):
        """By position: the set of positions reachable by `callees` (the code's call edges), the position itself excluded."""
        memo = {}

        def go(p):
            if p in memo:
                return memo[p]
            memo[p] = set()  # call graph is acyclic when gated
            r = set()
            for c in s.S[p]["callees"]:
                if c in s.S and c != p:
                    r.add(c)
                    r |= go(c)
            memo[p] = r
            return r
        return {p: go(p) for p in s.S}


def ints(x):
    return [int(v) for v in x.split(",")] if x else []


def load_pos(run):
    d = {}
    path = os.path.join(R, run, "pos.tsv")
    for l in open(path, encoding="utf-8"):
        f = l.rstrip("\n").split("\t")
        if not f or len(f) < 3:
            continue
        t = d.setdefault(f[1], Term(f[1]))
        if f[0] == "S":
            sites = [None if x == "-" else ints(x) for x in f[9].split(";")] if len(f) > 9 and f[9] else []
            t.S[int(f[2])] = dict(src=f[3], ins=int(f[4]), locals=int(f[5]), width=int(f[6]), callees=ints(f[7]), statics=ints(f[8]), sites=sites)
        elif f[0] == "G":
            t.kind = f[2]
        elif f[0] == "P":
            t.P[(int(f[2]), f[3], f[4])] = [a + int(b) for a, b in zip(t.P[(int(f[2]), f[3], f[4])], f[5:11])]
        elif f[0] == "I":
            t.I[int(f[2])] = [int(x) for x in f[3:27]]
    return d


def replay(run):
    """{hash: (verdict, work, ms)} from <run>/replay.tsv."""
    return {f[0]: (f[1], int(f[3]), int(f[4])) for f in (l.rstrip("\n").split("\t") for l in open(os.path.join(R, run, "replay.tsv"), encoding="utf-8"))}


def ols(X, y):
    k = len(X[0])
    A = [[sum(r[i] * r[j] for r in X) for j in range(k)] + [sum(r[i] * v for r, v in zip(X, y))] for i in range(k)]
    for i in range(k):
        p = max(range(i, k), key=lambda r: abs(A[r][i]))
        A[i], A[p] = A[p], A[i]
        for r in range(k):
            if r != i:
                f = A[r][i] / A[i][i]
                A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return [A[i][k] / A[i][i] for i in range(k)]


def r2_resid(X, y, b):
    pred = [sum(c * x for c, x in zip(b, r)) for r in X]
    res = [v - p for v, p in zip(y, pred)]
    m = sum(y) / len(y)
    sst = sum((v - m) ** 2 for v in y) or 1
    return 1 - sum(e * e for e in res) / sst, res


def pct(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def corr(a, b):
    ma, mb = sum(a) / len(a), sum(b) / len(b)
    sa = sum((x - ma) ** 2 for x in a) ** .5
    sb = sum((x - mb) ** 2 for x in b) ** .5
    return sum((x - ma) * (y - mb) for x, y in zip(a, b)) / (sa * sb) if sa and sb else float("nan")
