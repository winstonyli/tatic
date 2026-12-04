"""wd_a3: within-class control on existing data: positions with the same lambda hash and the same callee count, in modules of
different position counts n: does sim_whnf (and build) work per occurrence grow with n? Pooled slope of the work on n inside
each (hash, cs) class (classes with >=2 distinct n spreads). Runs: wc-split2b, wc-over12, wc-mid12 pooled. No stdin."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
runs = sys.argv[1:] or ["2026-12-04-wc-split2b", "2026-12-04-wc-over12", "2026-12-04-wc-mid12"]
G = collections.defaultdict(list)
for run in runs:
    for h, t in load_pos(run).items():
        if t.kind != "Accepted": continue
        n = t.npos()
        for p, s in t.S.items():
            cs = len(s["callees"])
            G[(s["src"], cs, s["ins"])].append((n, t.work(phase="sim_whnf", pos=p), t.work(phase="stmt_real", pos=p) + t.work(phase="prove_real", pos=p), t.work(phase="sim", pos=p) + t.work(phase="sim_eq", pos=p)))
def slopes(idx):
    num = den = 0; ng = 0; cnt = 0
    for k, v in G.items():
        ns = {x[0] for x in v}
        if len(ns) < 2 or max(ns) - min(ns) < 20: continue
        m = len(v); mn = sum(x[0] for x in v) / m; mw = sum(x[idx] for x in v) / m
        num += sum((x[0] - mn) * (x[idx] - mw) for x in v); den += sum((x[0] - mn) ** 2 for x in v); ng += 1; cnt += m
    return num / den if den else float("nan"), ng, cnt
for name, idx in (("sim_whnf", 1), ("build (stmt_real+prove_real)", 2), ("sim+sim_eq", 3)):
    print(name, "pooled within-class slope per module position: %.2f  (classes %d, occurrences %d)" % slopes(idx))
# by cs class
for lo, hi in ((0, 0), (1, 1), (2, 4), (5, 99)):
    keep = {k: v for k, v in G.items() if lo <= k[1] <= hi}
    G2 = G; G = keep
    print("cs in", (lo, hi), "whnf %.2f classes %d occ %d" % slopes(1), "| build %.2f" % slopes(2)[0])
    G = G2
