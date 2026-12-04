"""wb Q3c: module shape against work. Usage: python -P wb_q3c_shape.py SHAPERUN < /dev/null, SHAPERUN being the all-hash pass at a
tiny budget (split.tsv's last 4 columns: instructions, widest record's locals, call edges, records). Regresses completed
terms' work (and the phase works of the split2 run) on pos, instructions, frame width and edges, and shows how the frame
width and instructions per position move with module size."""
import os, sys, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

rows = load()
for f in tsv(os.path.join(R, sys.argv[1], "split.tsv")):
    n = list(map(int, f[2:]))
    assert len(n) == 24, len(n)
    r = rows[f[0]]
    r["ins"], r["ml"], r["edges"], r["recs"] = n[20:24]
    r["w"] = r["w21"] if r["v21"] == "Accepted" else (r["w23"] if r["v23"] == "Accepted" else None)
R_ = list(rows.values())
done = [r for r in R_ if r["w"] and r["recs"]]
over = [r for r in R_ if not r["w"]]
print("completed", len(done), "over", len(over))
print("recs vs pos_unshared: recs - pu quantiles", [pct([r["recs"] - r["pos_unshared"] for r in R_], q) for q in (0, .5, 1)])
print("\nmodule shape by pu band: n, records, instructions/record, frame width (max locals), edges/record, work/record")
for lo, hi in ((0, 1), (1, 10), (10, 30), (30, 60), (60, 100), (100, 160), (160, 300)):
    s = [r for r in R_ if lo <= r["pos_unshared"] < hi]
    d = [r for r in s if r["w"]]
    if not s: continue
    print(f"  pu[{lo:3d},{hi:3d}) n={len(s):4d} recs med {pct([r['recs'] for r in s],.5):4d}  ins/rec {pct([r['ins']/r['recs'] for r in s],.5):6.1f}  fw med {pct([r['ml'] for r in s],.5):3d} max {max(r['ml'] for r in s):3d}  edges/rec {pct([r['edges']/r['recs'] for r in s],.5):4.2f}" + (f"  work/rec {pct([r['w']/r['recs'] for r in d],.5):8.0f}" if d else ""))

def fit(name, feats, pool, y="w"):
    ok = [r for r in pool if all(r[f] > 0 for f in feats)]
    X = [[1.0] + [math.log(r[f]) for f in feats] for r in ok]
    yy = [math.log(r[y]) for r in ok]
    b = ols(X, yy); r2, res = r2_resid(X, yy, b)
    print(f"  {name:28s} n={len(ok):4d} R2={r2:.3f} sd={(sum(e*e for e in res)/len(res))**.5:.3f} " + " ".join(f"{f}:{c:.2f}" for f, c in zip(feats, b[1:])) + f" c={math.exp(b[0]):.0f}")
print("\nlog-log fits of work on completed terms")
for feats in (["recs"], ["ins"], ["recs", "ml"], ["ins", "ml"], ["recs", "ins"], ["recs", "ins", "ml"], ["recs", "ins", "ml", "edges"], ["pos_unshared", "ml"], ["pos_unshared", "ins", "ml"], ["ins", "edges"]):
    fit("+".join(feats), feats, done)
print("\nlinear fit work = b0 + b1*recs + b2*ins + b3*recs*ml (R2)")
for cols in (("recs",), ("ins",), ("recs", "ins"), ("recs", "rml"), ("ins", "rml"), ("recs", "ins", "rml"), ("recs", "recs2"), ("ins", "ins2"), ("recs", "recs2", "ins")):
    for r in done:
        r["rml"] = r["recs"] * r["ml"]; r["recs2"] = r["recs"] ** 2; r["ins2"] = r["ins"] ** 2
    X = [[1.0] + [float(r[c]) for c in cols] for r in done]
    y = [float(r["w"]) for r in done]
    b = ols(X, y); r2, res = r2_resid(X, y, b)
    print(f"  {'+'.join(cols):24s} R2={r2:.4f} coeffs " + " ".join(f"{c:.1f}" for c in b) + f" rel resid sd {(sum((e/v)**2 for e, v in zip(res, y))/len(y))**.5:.3f}")
# predicted work for the 103 over 2^23 and for all over 2^21 by the best of the fits (quadratic in recs)
cols = ("recs", "recs2")
X = [[1.0] + [float(r[c]) for c in cols] for r in done]
b = ols(X, [float(r["w"]) for r in done])
pred = lambda r: b[0] + b[1] * r["recs"] + b[2] * r["recs"] ** 2
o = [r for r in over]
print("\nquadratic-in-records fit predicts for the 103 over 2^23: M quantiles", [round(pct([pred(r) for r in o], q) / 1e6, 1) for q in (0, .5, 1)])
print("frame width (max locals) distribution: accepted<=2^21 / over", sorted(collections.Counter(r["ml"] for r in R_ if r["v21"] == "Accepted").items())[:12], sorted(collections.Counter(r["ml"] for r in o).items()))
