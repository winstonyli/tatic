"""wb: shared loader for the work-budget analysis (spike f-reach, 2026-12-03). Joins the baseline census tests.tsv,
replay.tsv (2^21 and 2^23 runs) and reach.tsv by hash; term size is parsed from the printed term. No numpy: pure python."""
import os, re, math, collections

R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")
CENSUS = R + "/2026-12-03-gatecov-census-fr/tests.tsv"
REACH = R + "/2026-12-03-freach-r21b/reach.tsv"
REP21 = R + "/2026-12-03-freach-r21b/replay.tsv"
REP23 = R + "/2026-12-03-freach-r23/replay.tsv"
RCOLS = "hash nest pos_shared pos_unshared ok cyc_all cyc_precise cyc_static sites maxclass sumclass passes records_cycle".split()


def tsv(p):
    return [l.rstrip("\n").split("\t") for l in open(p, encoding="utf-8") if l.strip()]


def term_stats(t):
    toks = re.findall(r"[()]|[^\s()]+", t)
    atoms = [x for x in toks if x not in "()"]
    return dict(
        size=len(atoms), lam=t.count("(lam ") + t.count("(rec "), recs=t.count("(rec "), lets=t.count("(let "),
        ifs=t.count("(if "), chars=len(t), depth=max(itertools_depth(toks), 0))


def itertools_depth(toks):
    d = m = 0
    for x in toks:
        if x == "(":
            d += 1
            m = max(m, d)
        elif x == ")":
            d -= 1
    return m


def load():
    rows = {}
    tests = collections.defaultdict(list)
    for f in tsv(CENSUS):
        h = f[0]
        tests[h].append(f[5])
        if h not in rows:
            rows[h] = dict(hash=h, base_verdict=f[1], base_reason=f[2], prover=f[3], arity=int(f[4]), test=f[5], term=f[6], **term_stats(f[6]))
    for h, ts in tests.items():
        rows[h]["tests"] = ts
    for f in tsv(REACH):
        r = rows[f[0]]
        for c, v in zip(RCOLS[1:], f[1:]):
            r[c] = int(v) if v.lstrip("-").isdigit() else None
    for tag, p in (("21", REP21), ("23", REP23)):
        for f in tsv(p):
            r = rows[f[0]]
            r["v" + tag], r["why" + tag], r["w" + tag], r["ms" + tag] = f[1], f[2], int(f[3]), int(f[4])
    return rows


def ols(X, y):
    """Least squares by normal equations (Gauss-Jordan); X rows include the constant. Returns coefficients."""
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
    sst = sum((v - m) ** 2 for v in y)
    return 1 - sum(e * e for e in res) / sst, res


def pct(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]
