"""wd_a0: does the wd instrumentation leave the gate's work unchanged? Per term, work of run A against run B (replay.tsv), as
ratios: n, how many terms differ, max |ratio-1|, total ratio. usage: wd_a0_same.py RUN_A RUN_B. No stdin."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from wd_load import *
a, b = replay(sys.argv[1]), replay(sys.argv[2])
ks = [k for k in a if k in b]
rs = [(b[k][1] / a[k][1] if a[k][1] else 1.0, k) for k in ks]
print("terms", len(ks), "verdicts differ", sum(a[k][0] != b[k][0] for k in ks), "work differs", sum(a[k][1] != b[k][1] for k in ks),
      "max |r-1| %.5f" % max(abs(r - 1) for r, _ in rs), "total ratio %.6f" % (sum(b[k][1] for k in ks) / sum(a[k][1] for k in ks)))
