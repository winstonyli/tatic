"""wd_a2: does a position's simulation whnf work follow its own size and its callee fan-out (table chain length)? Per
position of run wc-split2b: sim_whnf work against ins, number of callees (cs), sites with a call, picks. Also the same
for build work (stmt_real + prove_real). No stdin."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
run = sys.argv[1] if len(sys.argv) > 1 else "2026-12-04-wc-split2b"
d = load_pos(run)
X, Y, Yb, meta = [], [], [], []
for h, t in d.items():
    if t.kind != "Accepted": continue
    n = t.npos()
    for p, s in t.S.items():
        cs = len(s["callees"])
        w = t.work(phase="sim_whnf", pos=p)
        wb = t.work(phase="stmt_real", pos=p) + t.work(phase="prove_real", pos=p)
        X.append((1, s["ins"], cs, n)); Y.append(w); Yb.append(wb); meta.append((n, cs, s["ins"], t.info(p, "wh_calls")))
print("positions", len(X))
for name, y in (("sim_whnf", Y), ("build", Yb)):
    for cols in ([0, 1], [0, 1, 2], [0, 1, 2, 3]):
        Z = [[r[c] for c in cols] for r in X]
        b = ols(Z, y); r2, _ = r2_resid(Z, y, b)
        print(name, [("1", "ins", "cs", "n")[c] for c in cols], [round(v, 2) for v in b], "R2", round(r2, 3))
# by callee-count bucket and module size
import collections
B = collections.defaultdict(lambda: [0, 0, 0, 0])
for (n, cs, ins, whc), w, wb in zip(meta, Y, Yb):
    nb = 0 if n < 20 else 1 if n < 80 else 2
    cb = 0 if cs == 0 else 1 if cs == 1 else 2 if cs < 5 else 3 if cs < 15 else 4
    r = B[(nb, cb)]; r[0] += 1; r[1] += w; r[2] += wb; r[3] += ins
print("nbucket cbucket count whnf/pos build/pos ins/pos")
for k in sorted(B): r = B[k]; print(k, r[0], round(r[1] / r[0]), round(r[2] / r[0]), round(r[3] / r[0], 1))
