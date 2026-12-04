"""wc_v: independent N2 recompute (adversarial check, 2026-12-04). Usage: python -P wc_v_n2.py RUN [RUN..] < /dev/null.
Parses pos.tsv raw; per term sums work by (phase, kernel worker); quadratic fit work = a + b pu + c pu^2 (own normal-equation solver, via fractions),
over all terms and over pu>=40 only; prints c by phase, by worker, and phase x worker for the biggest cells."""
import os, sys, collections
from fractions import Fraction as F
R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")
K = "infer whnf nf conv shift inst".split()
pu = collections.Counter(); W = collections.defaultdict(lambda: collections.defaultdict(int)); kind = {}
for r in sys.argv[1:]:
    for l in open(os.path.join(R, r, "pos.tsv")):
        f = l.rstrip("\n").split("\t")
        if f[0] == "S": pu[f[1]] += 1
        elif f[0] == "G": kind[f[1]] = f[2]
        elif f[0] == "P":
            for i, x in enumerate(f[5:11]): W[f[1]][(f[3], K[i])] += int(x)
terms = [h for h in pu if kind.get(h) == "Accepted"]
def quad(xs, ys):
    n = 3; A = [[F(sum(x ** (i + j) for x in xs)) for j in range(n)] + [F(sum(y * x ** i for x, y in zip(xs, ys)))] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(A[r][i])); A[i], A[p] = A[p], A[i]
        for r in range(n):
            if r != i:
                f = A[r][i] / A[i][i]; A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return [float(A[i][n] / A[i][i]) for i in range(n)]
for lo in (0, 40):
    T = [h for h in terms if pu[h] >= lo]; xs = [pu[h] for h in T]
    print(f"== terms {len(T)} pu>={lo}: total work {sum(sum(W[h].values()) for h in T)/1e6:.2f}M")
    tot = quad(xs, [sum(W[h].values()) for h in T]); print(f"  total: a={tot[0]:.0f} b={tot[1]:.0f} c={tot[2]:.1f}")
    phs = sorted({ph for h in T for ph, _ in W[h]})
    cp = {ph: quad(xs, [sum(v for (p, k), v in W[h].items() if p == ph) for h in T])[2] for ph in phs}
    print("  c by phase:", {k: round(v, 1) for k, v in cp.items() if abs(v) > .5})
    ck = {k: quad(xs, [sum(v for (p, kk), v in W[h].items() if kk == k) for h in T])[2] for k in K}
    print("  c by worker:", {k: round(v, 1) for k, v in ck.items()}, "sum", round(sum(ck.values()), 1))
    for ph in ("sim_whnf", "prove_real", "stmt_real", "check"):
        print(f"  {ph} by worker:", {k: round(quad(xs, [W[h].get((ph, k), 0) for h in T])[2], 1) for k in K})
