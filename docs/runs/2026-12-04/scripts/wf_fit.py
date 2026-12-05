"""wf_fit.py BASE:ARM [BASE:ARM ..]: P1 spike (freach5, 2026-12-04). Pools the terms of several (earlier unshared run, pruned run) pairs, keeps those Accepted in
both, and fits work = a + b p + c p^2 on the positions p (S rows of pos.tsv) before and after, for all pooled terms and for p under 160 (the
range of doc 15's fit "What gate work is made of once lambdas are unshared"). Also the share of the quadratic term at p = 100 and 250, and
the pooled work ratio by position band. Imports wf_analyze (same folder). Pure python; no stdin."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wf_analyze import rd, positions, quad, pct

rows = []
for pair in sys.argv[1:]:
    b, a = pair.split(":")
    B, A, PB, PA = rd(b), rd(a), positions(b), positions(a)
    rows += [(h, PB[h], B[h][2], PA[h], A[h][2]) for h in B if h in A and B[h][0] == "Accepted" and A[h][0] == "Accepted"]
print(f"pooled terms Accepted in both: {len(rows)}")
for lab, pool in (("all", rows), ("p<160", [r for r in rows if r[1] < 160])):
    fb, fa = quad([(r[1], r[2]) for r in pool]), quad([(r[3], r[4]) for r in pool])
    print(f"quadratic fit ({lab}, n={len(pool)}): before {fb[0]:.0f} + {fb[1]:.0f} p + {fb[2]:.1f} p^2 (R2 {fb[3]:.3f}); after {fa[0]:.0f} + {fa[1]:.0f} p + {fa[2]:.1f} p^2 (R2 {fa[3]:.3f})")
    for p in (50, 100, 250):
        wb, wa = fb[0] + fb[1] * p + fb[2] * p * p, fa[0] + fa[1] * p + fa[2] * p * p
        print(f"   at p={p}: before {wb/1e6:.2f} M (quadratic share {fb[2]*p*p/wb:.2f}), after {wa/1e6:.2f} M (share {fa[2]*p*p/wa:.2f}), ratio {wa/wb:.3f}")
bands = [(0, 20), (20, 60), (60, 100), (100, 160), (160, 250), (250, 10**6)]
print("work ratio by position band (p of the base): n, base total M, arm total M, ratio, median per-term ratio")
for lo, hi in bands:
    pool = [r for r in rows if lo <= r[1] < hi]
    if pool:
        sb, sa = sum(r[2] for r in pool), sum(r[4] for r in pool)
        print(f"   [{lo},{hi}) n={len(pool)} {sb/1e6:.2f} {sa/1e6:.2f} {sa/sb:.3f} median {pct([r[4]/r[2] for r in pool], .5):.3f}")
