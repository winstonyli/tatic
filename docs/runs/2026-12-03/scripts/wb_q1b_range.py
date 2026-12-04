"""wb Q1b: does the work law that holds under 2^21 extend to the terms that finish between 2^21 and 2^23, and what does it
predict for the 103 over 2^23. Fits on all completed terms (w = w21 if Accepted at 2^21 else w23), per generator family,
and prints predicted work for each over-budget term (lower-bound check)."""
import math, collections, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

rows = load()
R_ = list(rows.values())
for r in R_:
    if r["v21"] == "Accepted":
        r["w"] = r["w21"]
    elif r["v23"] == "Accepted":
        r["w"] = r["w23"]
    else:
        r["w"] = None
done = [r for r in R_ if r["w"]]
over = [r for r in R_ if r["w"] is None]
print("completed", len(done), "over23", len(over))

def fit(name, feats, pool):
    ok = [r for r in pool if all((r[f] or 0) > 0 for f in feats)]
    X = [[1.0] + [math.log(r[f]) for f in feats] for r in ok]
    y = [math.log(r["w"]) for r in ok]
    b = ols(X, y); r2, res = r2_resid(X, y, b)
    sd = (sum(e * e for e in res) / len(res)) ** .5
    print(f"{name:34s} n={len(ok):4d} R2={r2:.3f} sd={sd:.2f} " + ", ".join(f"{f}:{c:.3f}" for f, c in zip(feats, b[1:])) + f" c={math.exp(b[0]):.0f}")
    return b

print("\nlog-log over ALL completed")
for feats in (["pos_unshared"], ["sites"], ["sumclass"], ["size"], ["pos_unshared", "sites"], ["pos_unshared", "size"]):
    fit("+".join(feats), feats, done)
print("\nlocal exponent of work in pos_unshared, by window (completed terms)")
for lo, hi in ((1, 8), (8, 20), (20, 40), (40, 60), (60, 100), (100, 160)):
    sub = [r for r in done if lo <= r["pos_unshared"] < hi]
    if len(sub) > 8:
        fit(f"pu in [{lo},{hi})", ["pos_unshared"], sub)
print("\nlinear fit w = a + b*pu + c*pu^2 over windows of completed terms")
for lo, hi in ((1, 60), (1, 160), (60, 160)):
    sub = [r for r in done if lo <= r["pos_unshared"] < hi]
    X = [[1.0, float(r["pos_unshared"]), float(r["pos_unshared"]) ** 2] for r in sub]
    y = [float(r["w"]) for r in sub]
    b = ols(X, y); r2, res = r2_resid(X, y, b)
    print(f"[{lo},{hi}) n={len(sub)} R2={r2:.4f} a={b[0]:.0f} b={b[1]:.0f} c={b[2]:.1f}  rel resid sd={ (sum((e/v)**2 for e,v in zip(res,y))/len(y))**.5:.3f}")
# straight line through completed terms in the over-application family only vs the rest
print("\nresidual of the 'pos_unshared' power law fitted to Accepted@2^21 only, on terms finishing in (2^21, 2^23]")
acc = [r for r in R_ if r["v21"] == "Accepted" and (r["pos_unshared"] or 0) > 0]
X = [[1.0, math.log(r["pos_unshared"])] for r in acc]; y = [math.log(r["w"]) for r in acc]
b = ols(X, y)
mid = [r for r in R_ if r["v21"] != "Accepted" and r["v23"] == "Accepted" and r["pos_unshared"]]
res = [math.log(r["w"]) - (b[0] + b[1] * math.log(r["pos_unshared"])) for r in mid]
print("exp", round(b[1], 3), "const", round(math.exp(b[0])), "n", len(res), "mean log resid", round(sum(res) / len(res), 3), "-> x%.2f" % math.exp(sum(res) / len(res)), "range x%.2f..x%.2f" % (math.exp(min(res)), math.exp(max(res))))
pred = lambda r: math.exp(b[0]) * r["pos_unshared"] ** b[1]
print("\npredicted (small-term power law) work for the 103 over-2^23: quantiles", [round(pct([pred(r) for r in over], q) / 1e6, 1) for q in (0, .25, .5, .75, 1)], "M")
# using the completed-only fit
b2 = fit("all-completed pu", ["pos_unshared"], done)
pred2 = lambda r: math.exp(b2[0]) * r["pos_unshared"] ** b2[1]
print("predicted (all-completed fit) work for over-2^23: quantiles", [round(pct([pred2(r) for r in over], q) / 1e6, 1) for q in (0, .25, .5, .75, 1)], "M")
print("predicted needs: share of the 103 predicted under 2^25 (33.5M):", sum(pred2(r) < 2 ** 25 for r in over), "under 2^27:", sum(pred2(r) < 2 ** 27 for r in over), "under 2^26:", sum(pred2(r) < 2 ** 26 for r in over))
# time per unit work in the big ones
print("\nms per M work vs pos_unshared (completed, all)")
for lo, hi in ((0, 10), (10, 40), (40, 90), (90, 160)):
    sub = [r for r in done if lo <= r["pos_unshared"] < hi and r["w"] > 2e5]
    ms = [(r["ms21"] if r["v21"] == "Accepted" else r["ms23"]) / (r["w"] / 1e6) for r in sub]
    if ms:
        print(f"pu[{lo},{hi}) n={len(sub)} ms/Mwork med={pct(ms,.5):.0f} p10={pct(ms,.1):.0f} p90={pct(ms,.9):.0f}")
# the 103's attributes: by generator; which have pos_unshared etc.
print("\nover-2^23 pos_unshared histogram (bins of 20)", sorted(collections.Counter(r["pos_unshared"] // 20 * 20 for r in over).items()))
print("completed-only share by test family where pu >= 60:", collections.Counter(r["tests"][0].rsplit("::", 1)[0][:40] for r in done if r["pos_unshared"] >= 60))
# size-by-pu ratio  (unshared positions per term atom)
print("\npu/size ratio quantiles done vs over", [round(pct([r["pos_unshared"] / r["size"] for r in done if r["pos_unshared"]], q), 3) for q in (.1, .5, .9)], [round(pct([r["pos_unshared"] / r["size"] for r in over], q), 3) for q in (.1, .5, .9)])
print("shared/unshared ratio (blow-up from unsharing) quantiles done/over", [round(pct([r["pos_unshared"] / max(r["pos_shared"], 1) for r in done if r["pos_shared"]], q), 2) for q in (.1, .5, .9)], [round(pct([r["pos_unshared"] / max(r["pos_shared"], 1) for r in over], q), 2) for q in (.1, .5, .9)])
