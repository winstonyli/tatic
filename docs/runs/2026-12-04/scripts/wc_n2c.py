"""wc N2c: does the statement piece cost depend on the position's index? Usage: python -P wc_n2c.py RUN < /dev/null.
Per position of the terms with pu >= 60: stmt_real work (all sub-phases) against the position index p, pu, p/pu, the callee count and
the instruction count; and per-term the mean by index decile."""
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *
T = [t for t in load_pos(sys.argv[1]).values() if t.kind == "Accepted" and t.npos() >= 60]
rows = []
for t in T:
    for p, s in t.S.items():
        w = sum(sum(v) for (pp, ph, sb), v in t.P.items() if pp == p and ph == "stmt_real")
        rows.append(dict(p=p, pu=t.npos(), frac=p / t.npos(), ins=s["ins"], ncal=len(s["callees"]), w=w, h=t.h))
y = [float(r["w"]) for r in rows]
for cols in (["pu"], ["p"], ["frac"], ["pu", "p"], ["pu", "ins", "ncal"], ["pu", "p", "ins", "ncal"]):
    X = [[1.0] + [float(r[c]) for c in cols] for r in rows]
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    print(f"stmt_real per position ~ {'+'.join(cols):20s} R2={r2:.3f} {[round(c, 2) for c in b]}")
print("mean stmt_real by position-index decile (pooled), and by pu band x index tercile:")
for lo in range(0, 10):
    s = [r for r in rows if lo / 10 <= r["frac"] < (lo + 1) / 10]
    print(f"  frac [{lo/10:.1f},{(lo+1)/10:.1f}) n={len(s)} mean {sum(r['w'] for r in s)/len(s):.0f}  ins {sum(r['ins'] for r in s)/len(s):.1f} ncal {sum(r['ncal'] for r in s)/len(s):.2f}")
for lo, hi in ((60, 120), (120, 180), (180, 300)):
    g = [r for r in rows if lo <= r["pu"] < hi]
    print(f" pu [{lo},{hi}) n={len(g)} mean {sum(r['w'] for r in g)/len(g):.0f}", [round(sum(r['w'] for r in g if a <= r['frac'] < b)/max(1, len([r for r in g if a <= r['frac'] < b]))) for a, b in ((0, .33), (.33, .66), (.66, 1.01))])
