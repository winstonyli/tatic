"""wd_b2: per `Ctxt::real` miss (E rows: counters' exclusive increase over the miss): what the work of a piece build follows.
Candidates: M (members of the call_indirect handler's dynamic sets, term-level = ci_member / ci entries), the context depth at the
miss, picks (the table chain length), the module's position count n. Regresses event work, and event work without the
call_indirect site, on them; prints the site split of the mean event, and the lift l of the bm lift against depth.
usage: wd_b2_events.py RUN [RUN...] (pooled). No stdin."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
runs = sys.argv[1:]
ev = []  # (n, M, e)
for r in runs:
    for t in load_pos(r).values():
        if t.kind != "Accepted" or t.npos() < 2: continue
        ent = t.tally("ci", "count")
        M = t.tally("ci_member", "count") / ent if ent else 0
        for e in t.E:
            ev.append((t.npos(), M, e))
print("events", len(ev), "(proving %d)" % sum(e["proving"] for _, _, e in ev))
def reg(name, y, cols, names):
    X = [[f(n, M, e) for f in cols] for n, M, e in ev]
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    print("  %-34s R2 %.3f  " % (name, r2) + "  ".join("%s %.2f" % (nm, v) for nm, v in zip(names, b)))
one = lambda n, M, e: 1
Mf = lambda n, M, e: M
nf = lambda n, M, e: n
df = lambda n, M, e: e["depth"]
pf = lambda n, M, e: e["picks"]
y = [e["work"] for _, _, e in ev]
ynoci = [e["work"] - e["ci_work"] for _, _, e in ev]
yci = [e["ci_work"] for _, _, e in ev]
for nm, yy in (("event work", y), ("event work - ci site", ynoci), ("ci site work", yci)):
    print(nm)
    for cols, names in (([one, Mf], "1 M"), ([one, nf], "1 n"), ([one, df], "1 depth"), ([one, pf], "1 picks"), ([one, Mf, nf], "1 M n"), ([one, Mf, df, pf], "1 M depth picks"), ([one, Mf, nf, df, pf], "1 M n depth picks")):
        reg(" ".join(names.split()), yy, cols, names.split())
print("mean event, share of exclusive work by site (all events):")
tot = sum(e["work"] for _, _, e in ev)
for s in SITES[1:]:
    w = sum(e[s + "_work"] for _, _, e in ev)
    print("  %-8s %5.1f%%  at_calls/event %.1f  lift_l/event %.1f  count/event %.2f" % (s, 100 * w / tot, sum(e[s + "_at"] for _, _, e in ev) / len(ev), sum(e[s + "_lift_l"] for _, _, e in ev) / len(ev), sum(e[s + "_count"] for _, _, e in ev) / len(ev)))
print("  rest(none) %.1f%%" % (100 * (tot - sum(e[s + "_work"] for _, _, e in ev for s in SITES[1:])) / tot))
# bm lift: l against the context depth at the miss
pairs = [(e["depth"], e["liftbm_lift_l"], e["liftbm_count"]) for _, _, e in ev if e["liftbm_count"]]
print("bm lift: events %d, mean l %.2f, mean depth %.2f, corr(l, depth) %.3f, l - depth: min %d max %d" % (len(pairs), sum(p[1] for p in pairs) / len(pairs), sum(p[0] for p in pairs) / len(pairs), corr([p[1] for p in pairs], [p[0] for p in pairs]), min(p[1] - p[0] for p in pairs), max(p[1] - p[0] for p in pairs)))
# depth distribution by proving
by = collections.defaultdict(list)
for n, M, e in ev: by[(e["proving"], e["open_cs"] if e["proving"] else -1)].append(e["depth"])
print("depth at the miss, by the open proof's callee count (proving only), mean depth and 10 + open_cs:")
for k in sorted(by)[:8] + sorted(by)[-4:]:
    print("  proving=%d open_cs=%3d  n=%5d mean depth %.1f" % (k[0], k[1], len(by[k]), sum(by[k]) / len(by[k])))
