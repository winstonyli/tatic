"""wc N2d: the same lambda in modules of different size. Usage: python -P wc_n2d.py RUN [RUN..] < /dev/null. Groups the positions of all
Accepted terms by lambda source hash (leaves only: no callees) and, for hashes met in at least 4 terms of at least two sizes, prints the
statement-piece work (stmt_real, all sub-phases) and the proof-side rebuild work per occurrence against the module's position count pu."""
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *
T = []
for r in sys.argv[1:]:
    T += [t for t in load_pos(r).values() if t.kind == "Accepted" and t.S]
g = collections.defaultdict(list)
for t in T:
    for p, s in t.S.items():
        if s["callees"]: continue
        w = lambda ph, sb=None: sum(sum(v) for (pp, ph2, sb2), v in t.P.items() if pp == p and ph2 == ph and (sb is None or sb2 == sb))
        g[(s["src"], s["ins"], s["width"])].append((t.npos(), w("stmt_real"), w("stmt_real", "at"), w("stmt_real", "lift"), w("sim_whnf"), t.info(p, "real_prove"), w("prove_real")))
print("leaf lambda classes met in >= 4 module occurrences:", sum(1 for v in g.values() if len(v) >= 4))
xs, ys, ws = [], [], []
for k, v in sorted(g.items(), key=lambda kv: -len(kv[1])):
    if len(v) < 4 or len({a[0] for a in v}) < 2: continue
    sv = sorted(v)
    n = len(sv); lo, hi = sv[:n // 2], sv[n - n // 2:]
    m = lambda s, i: sum(a[i] for a in s) / len(s)
    print(f"  {k[0][:8]} ins={k[1]:2d} width={k[2]} n={n:3d} pu {m(lo,0):5.0f} -> {m(hi,0):5.0f} : stmt_real {m(lo,1):7.0f} -> {m(hi,1):7.0f}  (at {m(lo,2):6.0f}->{m(hi,2):6.0f} lift {m(lo,3):6.0f}->{m(hi,3):6.0f}) sim_whnf {m(lo,4):7.0f} -> {m(hi,4):7.0f}  real_prove {m(lo,5):.1f}->{m(hi,5):.1f}")
    for a in v:
        xs.append(a[0]); ys.append(a[1]); ws.append(a[4])
# within-class fit: demean by class
import statistics
cls = [v for v in g.values() if len(v) >= 4 and len({a[0] for a in v}) >= 2]
X, Y, W = [], [], []
for v in cls:
    mp = sum(a[0] for a in v) / len(v); my = sum(a[1] for a in v) / len(v); mw = sum(a[4] for a in v) / len(v)
    for a in v:
        X.append([a[0] - mp]); Y.append(a[1] - my); W.append(a[4] - mw)
if X:
    sx = sum(x[0] ** 2 for x in X)
    print(f"\nwithin-class slope of stmt_real on pu: {sum(x[0]*y for x,y in zip(X,Y))/sx:.2f} ticks per module position (n={len(X)} occurrences in {len(cls)} classes)")
    print(f"within-class slope of sim_whnf on pu: {sum(x[0]*y for x,y in zip(X,W))/sx:.2f}")
