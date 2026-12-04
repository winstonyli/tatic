"""wb Q1: what predicts gate work. Fits log-work on log-predictors over the terms the spike gate Accepted at 2^21 (work is
then the full cost), reports exponents and residuals, the over-budget terms by generator, and a lower-bound check. Run
`python -P wb_q1_fit.py < /dev/null`."""
import math, collections, sys
sys.path.insert(0, __file__.rsplit("\\", 1)[0].rsplit("/", 1)[0] if False else __import__("os").path.dirname(__file__))
from wb_join import *

rows = load()
R_ = list(rows.values())
print("n", len(R_))
print("verdict@21 x reason", collections.Counter((r["v21"], r["why21"][:40]) for r in R_).most_common(8))
print("verdict@23", collections.Counter((r["v23"], r["why23"][:40]) for r in R_).most_common(8))
print("base", collections.Counter((r["base_verdict"], r["base_reason"][:30]) for r in R_).most_common(6))
acc = [r for r in R_ if r["v21"] == "Accepted"]
print("accepted@21", len(acc), "of which base accepted", sum(r["base_verdict"] == "Accepted" for r in acc))
print("w21 quantiles accepted", [pct([r["w21"] for r in acc], q) for q in (0, .1, .5, .9, .99, 1)])

def fit(name, feats, pool, logy=True):
    ok = [r for r in pool if all((r[f] or 0) > 0 for f in feats)]
    X = [[1.0] + [math.log(r[f]) for f in feats] for r in ok]
    y = [math.log(r["w21"]) for r in ok]
    b = ols(X, y)
    r2, res = r2_resid(X, y, b)
    sd = (sum(e * e for e in res) / len(res)) ** .5
    print(f"{name:40s} n={len(ok):4d} R2={r2:.3f} resid_sd(log)={sd:.2f} (x{math.exp(sd):.2f}) exps=" + ", ".join(f"{f}:{c:.2f}" for f, c in zip(feats, b[1:])) + f" const={math.exp(b[0]):.0f}")
    return b

print("\n== fits on Accepted@2^21, log-log (work = c * prod feat^e)")
for feats in (["pos_unshared"], ["pos_shared"], ["sites"], ["size"], ["sumclass"], ["lam"], ["depth"],
              ["pos_unshared", "sites"], ["pos_unshared", "sumclass"], ["size", "pos_unshared"], ["size", "sumclass"],
              ["size", "pos_unshared", "sumclass"], ["size", "lam", "sites"]):
    fit("+".join(feats), feats, acc)
print("\n-- subsets of Accepted by nest")
for nest in (0, 1):
    sub = [r for r in acc if r["nest"] == nest]
    print("nest", nest, len(sub))
    for feats in (["pos_unshared"], ["size"], ["pos_unshared", "sites"], ["size", "sumclass"]):
        fit("  " + "+".join(feats), feats, sub)

print("\n== binned work by pos_unshared (Accepted@21): n, median, p90 work; slope between medians")
bins = collections.defaultdict(list)
for r in acc:
    bins[r["pos_unshared"]].append(r["w21"])
prev = None
for k in sorted(bins):
    if len(bins[k]) >= 3:
        m = pct(bins[k], .5)
        print(f"pu={k:3d} n={len(bins[k]):4d} med={m:9d} p90={pct(bins[k], .9):9d}")

print("\n== linear fits (work = a + b*x) R2 on Accepted@21")
for feats in (["pos_unshared"], ["sites"], ["size"], ["sumclass"], ["pos_unshared", "sumclass"], ["size", "sumclass"]):
    ok = acc
    X = [[1.0] + [float(r[f] or 0) for f in feats] for r in ok]
    y = [float(r["w21"]) for r in ok]
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    print("lin", feats, "R2=%.3f" % r2, [round(c, 1) for c in b])
# quadratic
for feats in (["pos_unshared"], ["sumclass"], ["sites"]):
    X = [[1.0, float(r[feats[0]] or 0), float(r[feats[0]] or 0) ** 2] for r in acc]
    y = [float(r["w21"]) for r in acc]
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    print("quad", feats, "R2=%.3f" % r2, [round(c, 2) for c in b])

# the lower bound: work of the over-budget (>=2^21 at v21 NotCovered budget) is censored; use 2^23 completions
over21 = [r for r in R_ if r["v21"] == "NotCovered" and "work budget" in r["why21"]]
over23 = [r for r in R_ if r["v23"] == "NotCovered" and "work budget" in r["why23"]]
done23 = [r for r in over21 if not (r["v23"] == "NotCovered" and "work budget" in r["why23"])]
print("\nover@21", len(over21), "over@23", len(over23), "completed between", len(done23))
print("of over@21, base verdict", collections.Counter(r["base_verdict"] for r in over21), "| over@23", collections.Counter(r["base_verdict"] for r in over23))
print("ok col over23", collections.Counter(r["ok"] for r in over23), "nest", collections.Counter(r["nest"] for r in over23))
print("done23 verdicts", collections.Counter(r["v23"] for r in done23))
print("w23 of done23 quantiles", [pct([r["w23"] for r in done23], q) for q in (0, .25, .5, .75, 1)])
print("ms23 of done23 quantiles", [pct([r["ms23"] for r in done23], q) for q in (0, .25, .5, .75, 1)])
print("ms23 over23 quantiles", [pct([r["ms23"] for r in over23], q) for q in (0, .25, .5, .75, 1)], "max", max(r["ms23"] for r in over23))
print("ms per Mwork (done23)", [round(pct([r["ms23"] / (r["w23"] / 1e6) for r in done23], q), 1) for q in (.1, .5, .9)])
print("ms per Mwork (acc21)", [round(pct([r["ms21"] / (r["w21"] / 1e6) for r in acc if r["w21"] > 1e5], q), 1) for q in (.1, .5, .9)])

print("\n== predictor distribution: accepted vs over23 (median, p90, max)")
for f in ("pos_unshared", "pos_shared", "sites", "sumclass", "maxclass", "size", "lam", "depth", "nest", "passes"):
    a = [r[f] for r in acc if r[f] is not None]; o = [r[f] for r in over23 if r[f] is not None]; d = [r[f] for r in done23 if r[f] is not None]
    print(f"{f:13s} acc med/p90/max {pct(a,.5)}/{pct(a,.9)}/{max(a)}   done23 {pct(d,.5)}/{pct(d,.9)}/{max(d)}   over23 {pct(o,.5)}/{pct(o,.9)}/{max(o)}")

print("\n== generator (test) of the over-budget terms; first test name per hash; test module prefix")
def gen(r):
    t = r["tests"][0]
    return t.rsplit("::", 1)[0]
def fam(r):
    t = r["tests"][0].rsplit("::", 1)[-1]
    return t
allgen = collections.Counter(gen(r) for r in R_)
og = collections.Counter(gen(r) for r in over23)
o21 = collections.Counter(gen(r) for r in over21)
for g, n in allgen.most_common():
    print(f"{g[:70]:70s} all={n:4d} over21={o21[g]:4d} over23={og[g]:4d}")
print("\nbase verdicts among over23 by generator")
print(collections.Counter((gen(r)) for r in over23 if r["base_verdict"] != "Accepted").most_common(5))
