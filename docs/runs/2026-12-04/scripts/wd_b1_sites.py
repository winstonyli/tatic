"""wd_b1: where the work goes by build site and whnf class (T rows), per run, with the quadratic fit work = a + b*pu + c*pu^2 over
the accepted terms (pu = positions) for each tag and phase, and the share of the total quadratic coefficient each carries.
Also members per call_indirect handler (ci_member count / ci entries) against pu. usage: wd_b1_sites.py RUN [RUN...] (pooled). No stdin."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
runs = sys.argv[1:]
terms = []
for r in runs:
    terms += [t for t in load_pos(r).values() if t.kind == "Accepted" and t.npos() >= 2]
print("terms", len(terms), "positions", sum(t.npos() for t in terms))
def fit(series):
    X = [(1, t.npos(), t.npos() ** 2) for t in terms]
    b = ols(X, series); r2, _ = r2_resid(X, series, b)
    return b, r2
tot = [t.work() for t in terms]
bt, r2t = fit(tot)
print("total work: a %.0f b %.1f c %.2f R2 %.3f; sum %d" % (bt[0], bt[1], bt[2], r2t, sum(tot)))
print("%-12s %12s %6s %9s %8s %6s" % ("series", "work", "share", "c/pu^2", "c share", "R2"))
rows = []
for tag in TAGS:
    if tag == "ci_member": continue
    s = [t.tally_work(tag) for t in terms]
    if not any(s): continue
    b, r2 = fit(s); rows.append((tag, sum(s), b[2], r2))
for ph in PHASES:
    s = [t.work(phase=ph) for t in terms]
    if not any(s): continue
    b, r2 = fit(s); rows.append(("ph:" + ph, sum(s), b[2], r2))
for name, w, c, r2 in rows:
    print("%-12s %12d %5.1f%% %9.2f %7.1f%% %6.3f" % (name, w, 100 * w / sum(tot), c, 100 * c / bt[2], r2))
print("-- members per call_indirect handler (ci_member / ci entries) vs pu")
for t in sorted(terms, key=lambda t: t.npos())[:: max(1, len(terms) // 14)]:
    ent = t.tally("ci", "count"); mem = t.tally("ci_member", "count")
    print("pu %4d  ci entries %6d  members/handler %6.1f  ci work/entry %7.1f  (members/pu %.3f)" % (t.npos(), ent, mem / max(ent, 1), t.tally_work("ci") / max(ent, 1), mem / max(ent, 1) / t.npos()))
