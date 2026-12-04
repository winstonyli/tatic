"""wd_b5: per-lift work of the bm lift (site liftbm) against its loose count l (= context depth) and the module's position count
n, on the T rows; the same on the ci-pruned run. usage: wd_b5_liftbm.py RUN [RUN...]. No stdin."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
for r in sys.argv[1:]:
    rows = []
    for t in load_pos(r).values():
        if t.kind != "Accepted" or t.npos() < 2: continue
        c = t.tally("liftbm", "count")
        if c: rows.append((t.npos(), t.tally("liftbm", "lift_l") / max(1, t.tally("liftbm", "lift_calls")), t.tally_work("liftbm") / c))
    print(r, "terms", len(rows))
    for nm, X in (("1 l", [(1, x[1]) for x in rows]), ("1 n", [(1, x[0]) for x in rows]), ("1 l n", [(1, x[1], x[0]) for x in rows])):
        b = ols(X, [x[2] for x in rows]); print("  work/lift ~ %-6s R2 %.3f %s" % (nm, r2_resid(X, [x[2] for x in rows], b)[0], [round(v, 2) for v in b]))
    print("  mean l %.1f  corr(l,n) %.2f" % (sum(x[1] for x in rows) / len(rows), corr([x[1] for x in rows], [x[0] for x in rows])))
