"""wb Q3b: which phase carries the superlinear term. Usage: python -P wb_q3b_growth.py RUNID [RUNID..] < /dev/null. For each
phase of the split runs, fits phase_work = a + b*pu + c*pu^2 over completed (Accepted) terms and prints per-position phase work
by pu band, so the growth of each phase's cost per position can be read off."""
import os, sys, collections, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

PH = ["other", "clos", "src", "stmt", "stmt_real", "prove_glue", "proof_open", "prove_real", "sim", "check", "sim_whnf", "sim_eq"]
rows = load()
recs = {}
for rid in sys.argv[1:]:
    for f in tsv(os.path.join(R, rid, "split.tsv")):
        nums = list(map(int, f[2:]))
        nph = {18: 10, 20: 12, 24: 12}[len(nums)]
        recs[f[0]] = dict(kind=f[1], ph=nums[:nph] + [0] * (12 - nph), cn=nums[nph:nph + 8], pu=rows[f[0]]["pos_unshared"], sites=rows[f[0]]["sites"])
acc = [x for x in recs.values() if x["kind"] == "Accepted" and x["pu"] >= 1]
print("terms", len(acc), "pu range", min(x["pu"] for x in acc), max(x["pu"] for x in acc))
print("\nphase = a + b*pu + c*pu^2   (R2; share of the phase's work at pu=50 / 150 that is the quadratic part)")
for i, p in enumerate(PH):
    y = [float(x["ph"][i]) for x in acc]
    if sum(y) == 0: continue
    X = [[1.0, float(x["pu"]), float(x["pu"]) ** 2] for x in acc]
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    q = lambda pu: b[2] * pu * pu / max(b[0] + b[1] * pu + b[2] * pu * pu, 1)
    print(f"  {p:11s} a={b[0]:10.0f} b={b[1]:8.0f} c={b[2]:7.1f}  R2={r2:.3f}  quad share @50={q(50):.2f} @150={q(150):.2f}   total@150={ (b[0]+b[1]*150+b[2]*150*150)/1e6:.2f}M")
print("\nper-position phase work by pu band (medians): band n  stmt_real prove_real sim_whnf check | total  | real_miss_prove/pu")
for lo, hi in ((1, 10), (10, 30), (30, 60), (60, 100), (100, 160), (160, 300)):
    s = [x for x in acc if lo <= x["pu"] < hi]
    if len(s) < 2: continue
    med = lambda i: pct([x["ph"][i] / x["pu"] for x in s], .5)
    tot = pct([sum(x["ph"]) / x["pu"] for x in s], .5)
    print(f"  pu[{lo:3d},{hi:3d}) n={len(s):2d}  {med(4):7.0f} {med(7):8.0f} {med(10):8.0f} {med(9):6.0f} | {tot:8.0f} | {pct([x['cn'][2] / x['pu'] for x in s], .5):5.2f}")

print("\n== phase work against pu and S = closure sum (Sum over positions of the size of its transitive callee closure, = the proof's real() misses)")
for x in acc:
    x["S"] = x["cn"][2]
for i, p in enumerate(PH):
    if p in ("stmt", "other", "clos", "src", "sim_eq", "prove_glue"): continue
    y = [float(x["ph"][i]) for x in acc]
    res = {}
    for name, cols in (("pu", ["pu"]), ("S", ["S"]), ("pu+S", ["pu", "S"]), ("pu+pu2", ["pu", "pu2"])):
        X = [[1.0] + [float(x["pu"] ** 2 if c == "pu2" else x[c]) for c in cols] for x in acc]
        b = ols(X, y); r2, _ = r2_resid(X, y, b)
        res[name] = (r2, b)
    print(f"  {p:11s} " + "  ".join(f"{k}: R2={v[0]:.4f}" for k, v in res.items()) + "   pu+S coeffs a=%.0f b_pu=%.0f b_S=%.0f" % tuple(res["pu+S"][1]))
tot = [float(sum(x["ph"])) for x in acc]
for name, cols in (("pu", ["pu"]), ("S", ["S"]), ("pu+S", ["pu", "S"]), ("pu+pu2", ["pu", "pu2"])):
    X = [[1.0] + [float(x["pu"] ** 2 if c == "pu2" else x[c]) for c in cols] for x in acc]
    b = ols(X, tot); r2, res = r2_resid(X, tot, b)
    print(f"  TOTAL work ~ {name:7s} R2={r2:.4f} coeffs {[round(c, 1) for c in b]}  rel resid sd {(sum((e/v)**2 for e, v in zip(res, tot))/len(tot))**.5:.3f}")
print("S/pu quantiles", [round(pct([x["S"] / x["pu"] for x in acc], q), 2) for q in (0, .5, 1)], " S vs pu: slope of log S on log pu")
X = [[1.0, math.log(x["pu"])] for x in acc if x["S"]]
b = ols(X, [math.log(x["S"]) for x in acc if x["S"]]); print("  S ~ pu^%.3f" % b[1])
