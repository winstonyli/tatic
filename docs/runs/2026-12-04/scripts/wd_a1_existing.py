"""wd_a1: what the existing n2n3 counters (run wc-split2b / over12 / mid12) say about candidates for the module-size growth:
per term, position count, mean callee count (static edges), mean depth, mean lift l, mean at distance, picks. No stdin."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
run = sys.argv[1] if len(sys.argv) > 1 else "2026-12-04-wc-split2b"
d = load_pos(run)
rows = []
for h, t in d.items():
    if t.kind != "Accepted" or t.npos() < 2:
        continue
    n = t.npos()
    cs = [len(t.S[p]["callees"]) for p in t.S]
    dep = [t.info(p, "depth") for p in t.S]
    pk = [t.info(p, "picks") for p in t.S]
    lc = sum(t.info(p, "lift_calls") for p in t.S); ll = sum(t.info(p, "lift_l") for p in t.S)
    lu = sum(t.info(p, "lift_used") for p in t.S)
    ac = sum(t.info(p, "at_calls") for p in t.S); ad = sum(t.info(p, "at_d") for p in t.S)
    rp = sum(t.info(p, "real_prove") for p in t.S); rs = sum(t.info(p, "real_stmt") for p in t.S)
    rows.append((n, sum(cs) / n, max(cs), sum(dep) / n, max(dep), sum(pk) / n, ll / max(lc, 1), lu / max(lc, 1), lc / n, ac / n, ad / max(ac, 1), rp / n, t.work()))
rows.sort()
print("n  mean_cs max_cs mean_depth max_depth mean_picks lift_l lift_used lifts/pos at/pos at_d/at realprove/pos work")
for r in rows:
    print(" ".join(f"{x:.1f}" if isinstance(x, float) else str(x) for x in r))
