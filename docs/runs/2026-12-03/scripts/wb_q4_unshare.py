"""wb Q4: cost of unsharing. Usage: python -P wb_q4_unshare.py MAINRUN < /dev/null. Joins main's gate replay (shared
modules, 2^21 default) with the spike's work per hash (r21b/r23); for terms Accepted on both prints the work ratio
spike/main by position-ratio band, and fits log(work ratio) on log(pos_unshared/pos_shared)."""
import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

rows = load()
main = {f[0]: (f[1], f[2], int(f[3]), int(f[4])) for f in tsv(os.path.join(R, sys.argv[1], "replay.tsv"))}
print("main replay verdicts:", collections.Counter(v[0] for v in main.values()))
both = []
for h, (v, why, w, ms) in main.items():
    r = rows[h]
    if v != "Accepted": continue
    sw = r["w21"] if r["v21"] == "Accepted" else (r["w23"] if r["v23"] == "Accepted" else None)
    if sw is None: continue
    both.append(dict(h=h, mw=w, sw=sw, ps=r.get("pos_shared") or 0, pu=r["pos_unshared"], mms=ms, sms=r["ms21"] if r["v21"] == "Accepted" else r["ms23"]))
print("accepted on both", len(both), " main-accepted but spike not within 2^23:", sum(1 for h, v in main.items() if v[0] == "Accepted" and not (rows[h]["v21"] == "Accepted" or rows[h]["v23"] == "Accepted")))
tm, ts = sum(b["mw"] for b in both), sum(b["sw"] for b in both)
print(f"total work main {tm/1e6:.1f}M spike {ts/1e6:.1f}M ratio {ts/tm:.3f}; total time main {sum(b['mms'] for b in both)/1e3:.0f}s spike {sum(b['sms'] for b in both)/1e3:.0f}s")
print("ratio spike/main work quantiles", [round(pct([b["sw"] / b["mw"] for b in both], q), 3) for q in (0, .1, .5, .9, 1)])
print("position ratio pu/ps quantiles", [round(pct([b["pu"] / b["ps"] for b in both if b["ps"]], q), 3) for q in (0, .1, .5, .9, 1)])
print("\nband by pu/ps: n, median pu/ps, median work ratio, p90 work ratio, median main work, median spike work")
for lo, hi in ((0, 1.001), (1.001, 1.1), (1.1, 1.3), (1.3, 2), (2, 9)):
    s = [b for b in both if b["ps"] and lo <= b["pu"] / b["ps"] < hi]
    if not s: continue
    print(f"  [{lo:5.3f},{hi:5.3f}) n={len(s):4d} pu/ps {pct([b['pu']/b['ps'] for b in s],.5):5.2f} ratio {pct([b['sw']/b['mw'] for b in s],.5):5.3f} p90 {pct([b['sw']/b['mw'] for b in s],.9):5.3f} main {pct([b['mw'] for b in s],.5):9.0f} spike {pct([b['sw'] for b in s],.5):9.0f}")
ok = [b for b in both if b["ps"] and b["pu"] and b["mw"]]
X = [[1.0, math.log(b["pu"] / b["ps"])] for b in ok]; y = [math.log(b["sw"] / b["mw"]) for b in ok]
c = ols(X, y); r2, _ = r2_resid(X, y, c)
print(f"\nlog(work ratio) = {c[0]:.3f} + {c[1]:.3f}*log(pu/ps)  R2={r2:.3f}")
X = [[1.0, math.log(b["ps"])] for b in ok]; y = [math.log(b["mw"]) for b in ok]
c = ols(X, y); r2, _ = r2_resid(X, y, c); print(f"main work ~ ps^{c[1]:.3f} R2={r2:.3f}")
X = [[1.0, float(b["ps"]), float(b["ps"]) ** 2] for b in ok]; c = ols(X, [float(b["mw"]) for b in ok]); r2, _ = r2_resid(X, [float(b["mw"]) for b in ok], c)
print(f"main work quadratic in ps: {c[0]:.0f} + {c[1]:.0f}*ps + {c[2]:.1f}*ps^2 R2={r2:.3f}")
# same-size comparison: main work at positions P vs spike work at positions P (the unsharing cost is the position growth alone if equal)
X = [[1.0, float(b["pu"]), float(b["pu"]) ** 2] for b in ok]; c2 = ols(X, [float(b["sw"]) for b in ok])
print(f"spike work quadratic in pu on these: {c2[0]:.0f} + {c2[1]:.0f}*pu + {c2[2]:.1f}*pu^2")
