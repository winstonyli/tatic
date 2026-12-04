"""wd_a4: within-class slopes (same lambda hash, same callee count, same ins; module position count n varies) of the
per-position counters and of the work by phase/sub/kernel worker, on wc-split2b + over12 + mid12. Which quantity moves with n
at fixed lambda and fixed callee count? Prints per cs class: slope per module position, mean at the smallest n. No stdin."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
runs = ["2026-12-04-wc-split2b", "2026-12-04-wc-over12", "2026-12-04-wc-mid12"]
cls = collections.defaultdict(list)
for run in runs:
    for h, t in load_pos(run).items():
        if t.kind != "Accepted": continue
        n = t.npos()
        for p, s in t.S.items():
            key = (s["src"], len(s["callees"]), s["ins"])
            v = {}
            for f in ("wh_calls", "at_calls", "at_d", "lift_calls", "lift_used", "lift_l", "real_stmt", "real_prove", "picks", "deq_calls", "open_calls", "sim_steps"):
                v[f] = t.info(p, f)
            for ph in ("sim_whnf", "sim_eq", "sim", "stmt_real", "prove_real", "proof_open", "stmt", "check"):
                v["W:" + ph] = t.work(phase=ph, pos=p)
            for kd in KINDS:
                v["K:" + kd + ":whnf"] = t.work(phase="sim_whnf", kinds=[kd], pos=p)
            v["S:lift"] = t.work(sub="lift", pos=p); v["S:at"] = t.work(sub="at", pos=p)
            cls[key].append((n, v))
def slope(group, f):
    num = den = 0; ng = 0
    for k, vs in group.items():
        ns = {x[0] for x in vs}
        if len(ns) < 2 or max(ns) - min(ns) < 20: continue
        m = len(vs); mn = sum(x[0] for x in vs) / m; mw = sum(x[1][f] for x in vs) / m
        num += sum((x[0] - mn) * (x[1][f] - mw) for x in vs); den += sum((x[0] - mn) ** 2 for x in vs); ng += 1
    return (num / den if den else float("nan")), ng
fields = list(next(iter(cls.values()))[0][1].keys())
for lo, hi in ((0, 0), (1, 1)):
    g = {k: v for k, v in cls.items() if lo <= k[1] <= hi}
    print("== callee count", lo, "classes with n-spread:", slope(g, "wh_calls")[1])
    for f in fields:
        s, ng = slope(g, f)
        print("  %-22s slope/module-pos %9.3f" % (f, s))
