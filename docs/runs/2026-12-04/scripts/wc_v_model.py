"""wc_v: tests the N3 what-if (doc 45 fit applied at pu -> distinct) against the shared main replay on the 1058 calibration terms.
Usage: python -P wc_v_model.py < /dev/null. Per band of pu: measured spike/main work, model-predicted spike/main (f(pu)/f(distinct)) and bound-predicted."""
import os, collections
R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")
def rep(r): return {f[0]: (f[1], int(f[3])) for f in (l.rstrip("\n").split("\t") for l in open(os.path.join(R, r, "replay.tsv")))}
run = "2026-12-04-wc-main1058"; rp = rep(run); mp = rep("2026-12-04-wb-main-replay")
src = collections.defaultdict(set); kind = {}; npos = collections.Counter()
for l in open(os.path.join(R, run, "pos.tsv")):
    f = l.rstrip("\n").split("\t")
    if f[0] == "S": src[f[1]].add(f[3]); npos[f[1]] += 1
    elif f[0] == "G": kind[f[1]] = f[2]
f = lambda p: 25985 + 19660 * p + 256.2 * p * p
rows = [(h, npos[h], len(src[h]), rp[h][1], mp[h][1]) for h in src if kind[h] == "Accepted" and h in mp and mp[h][0] == "Accepted"]
for lo, hi in ((0, 10), (10, 20), (20, 40), (40, 80), (80, 999)):
    s = [r for r in rows if lo <= r[1] < hi and r[1] > r[2]]
    if not s: continue
    W = sum(r[3] for r in s); M = sum(r[4] for r in s); P = sum(r[3] * f(r[2]) / f(r[1]) for r in s)
    print(f"pu[{lo},{hi}) with dups n={len(s)} spike {W/1e6:.2f}M main {M/1e6:.2f}M measured main/spike {M/W:.3f} model {P/W:.3f}")
s = [r for r in rows if r[1] > r[2]]
W = sum(r[3] for r in s); M = sum(r[4] for r in s); P = sum(r[3] * f(r[2]) / f(r[1]) for r in s)
print(f"all dup terms n={len(s)} main/spike measured {M/W:.3f} model {P/W:.3f}")
for lo, hi in ((0, .1), (.1, .2), (.2, .3), (.3, .5), (.5, 1.01)):
    s = [r for r in rows if r[1] > r[2] and lo <= 1 - r[2] / r[1] < hi]
    if not s: continue
    W = sum(r[3] for r in s); M = sum(r[4] for r in s); P = sum(r[3] * f(r[2]) / f(r[1]) for r in s)
    print(f"dup share [{lo},{hi}) n={len(s)} measured saving {(W-M)/W:.3f} model saving {(W-P)/W:.3f}")
