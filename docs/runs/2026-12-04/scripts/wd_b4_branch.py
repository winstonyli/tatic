"""wd_b4: the machine whnf at branch steps (T tag wh_m_br, the step's work before it reached a `choose`): per position, work per
step against M (members of the call_indirect handler's sets: term-level ci_member / ci entries), the module position count n,
the entry's instruction count and callee count. Per-step OLS, and the within-class slope (same lambda hash, callee count and
instruction count; modules of different size). usage: wd_b4_branch.py RUN [RUN...]. No stdin."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
rows = []  # (n, M, ins, cs, steps, work, key)
for r in sys.argv[1:]:
    for t in load_pos(r).values():
        if t.kind != "Accepted" or t.npos() < 2: continue
        ent = t.tally("ci", "count")
        M = t.tally("ci_member", "count") / ent if ent else 0
        for p, s in t.S.items():
            st = t.tally("wh_m_br", "count", p)
            if st: rows.append((t.npos(), M, s["ins"], len(s["callees"]), st, t.tally_work("wh_m_br", p), (s["src"], len(s["callees"]), s["ins"])))
print("positions with branch steps", len(rows), "of which steps", sum(r[4] for r in rows))
def reg(name, X, y, w=None):
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    print("  %-30s R2 %.3f  %s" % (name, r2, [round(v, 2) for v in b]))
y = [r[5] / r[4] for r in rows]  # per-step work
print("per-step work, positions with branch steps (unweighted):")
reg("1 M", [(1, r[1]) for r in rows], y)
reg("1 n", [(1, r[0]) for r in rows], y)
reg("1 M ins", [(1, r[1], r[2]) for r in rows], y)
reg("1 M ins cs", [(1, r[1], r[2], r[3]) for r in rows], y)
reg("1 M n ins cs", [(1, r[1], r[0], r[2], r[3]) for r in rows], y)
reg("1 n ins cs", [(1, r[0], r[2], r[3]) for r in rows], y)
print("steps per position vs ins, cs (mean %.2f): " % (sum(r[4] for r in rows) / len(rows)), "corr(steps, ins) %.2f corr(steps, cs) %.2f corr(steps, n) %.2f" % (corr([r[4] for r in rows], [r[2] for r in rows]), corr([r[4] for r in rows], [r[3] for r in rows]), corr([r[4] for r in rows], [r[0] for r in rows])))
G = collections.defaultdict(list)
for r in rows: G[r[6]].append(r)
num = den = 0; ng = 0; num2 = 0; sts = 0
for k, v in G.items():
    ns = {x[0] for x in v}
    if len(ns) < 2 or max(ns) - min(ns) < 20: continue
    m = len(v); mn = sum(x[0] for x in v) / m
    pw = [x[5] / x[4] for x in v]; mw = sum(pw) / m
    num += sum((x[0] - mn) * (a - mw) for x, a in zip(v, pw)); den += sum((x[0] - mn) ** 2 for x in v); ng += 1
    ms = sum(x[4] for x in v) / m
    num2 += sum((x[0] - mn) * (x[4] - ms) for x in v); sts += 1
print("within-class (same hash, cs, ins), %d classes: per-step work slope per module position %.2f; steps-per-position slope %.4f" % (ng, num / den, num2 / den))
for lo, hi in ((0, 40), (40, 100), (100, 400)):
    sel = [r for r in rows if lo <= r[0] < hi]
    if sel: print("  n in [%d,%d): positions %d, mean per-step work %.0f, mean M %.1f, per-step/M %.1f" % (lo, hi, len(sel), sum(r[5] for r in sel) / sum(r[4] for r in sel), sum(r[1] for r in sel) / len(sel), sum(r[5] for r in sel) / sum(r[4] for r in sel) / (sum(r[1] for r in sel) / len(sel))))
