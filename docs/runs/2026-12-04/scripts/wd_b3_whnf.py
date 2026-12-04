"""wd_b3: the simulation's whnf work by what the sim step turned out to be (T tags wh_m_*/wh_s_*: returns, branches, calls, other) and
the quadratic fit of each (work = a + b*pu + c*pu^2 over the accepted terms), with steps counted per class. Then per call-class
step: work per step against the module position count at fixed callee count. usage: wd_b3_whnf.py RUN [RUN...]. No stdin."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
runs = sys.argv[1:]
terms = []
for r in runs:
    terms += [t for t in load_pos(r).values() if t.kind == "Accepted" and t.npos() >= 2]
X = [(1, t.npos(), t.npos() ** 2) for t in terms]
whn = [t.work(phase="sim_whnf") for t in terms]
bw = ols(X, whn)
print("terms %d; sim_whnf total %d, c %.2f" % (len(terms), sum(whn), bw[2]))
for tag in TAGS[9:17]:
    s = [t.tally_work(tag) for t in terms]; cnt = sum(t.tally(tag, "count") for t in terms)
    b = ols(X, s); r2, _ = r2_resid(X, s, b)
    print("%-10s work %11d (%4.1f%% of whnf)  steps %8d  work/step %8.1f  c %7.2f (%5.1f%% of whnf c)  R2 %.3f" % (tag, sum(s), 100 * sum(s) / sum(whn), cnt, sum(s) / max(cnt, 1), b[2], 100 * b[2] / bw[2], r2))
print("-- by kernel worker, machine-side call steps / all whnf")
for kd in KINDS:
    wc = sum(t.tally(c, 2 + KINDS.index(kd) - 1) if False else 0 for t in terms for c in ())
cols = {k: i for i, k in enumerate(TCOLS)}
for tag in ("wh_m_call", "wh_m_ret", "wh_m_br", "wh_s_call"):
    print(tag, {kd: sum(t.tally(tag, kd) for t in terms) for kd in KINDS})
