"""f1 tax: c, the cost of one suspension in average ticks, from ctax_count.sh's counts (out.log of 2026-11-23-ctax-count-*).

Usage: python -P ctax_c.py <out.log> <work> <sites> <memo-sites> <unread> <S> <frontier> [<b2 out.log> <rerun ticks>] < /dev/null
kappa = I0 / work (instructions per tick, over the whole process: an over-estimate of a tick's cost, so c reads low).
Per site: create = (I1 - I0) / sites, memo = (I2 - I1) / sites, force = (I3 - I2) / sites, each over kappa.
A real suspension is created at each of S and forced at each read one (S - frontier); the memo insert replaces today's
insert at a memo site, so c_real leaves it out and c_prereg (the pre-registered recipe) keeps it.
"""
import sys
from statistics import median

log, work, sites, msites, unread, S, F = sys.argv[1], *map(int, sys.argv[2:8])
runs = {}
for line in open(log, encoding="utf-8"):
    p = line.split()
    if len(p) == 6 and p[1] == "mode" and p[3] == "batch":
        runs.setdefault(int(p[2]), {}).setdefault(int(p[4]), []).append(int(p[5]))
I = {}
for m in sorted(runs):
    # icount counts every process of the image name in the trace: another church-bv.exe running at the time adds a row
    # (m2 mode 1 batch 3 caught 8.07 G of the answer check 2026-11-23-ctax-answers-b2). Such a row is dropped and named.
    for b, v in runs[m].items():
        mid = median(v)
        for x in [x for x in v if x < mid / 2]:
            print(f"mode {m} batch {b}: dropped {x}, another process of the same image")
        runs[m][b] = [x for x in v if x >= mid / 2]
    allr = [x for b in runs[m].values() for x in b]
    I[m] = median(allr)
    per_batch = {b: median(v) for b, v in sorted(runs[m].items())}
    print(f"mode {m}: n {len(allr)} median {I[m]:.0f} max/best {max(allr) / min(allr):.5f} batch medians {per_batch}")
kappa = I[0] / work
print(f"kappa {kappa:.1f} instructions per tick (I0 {I[0]:.4g} / work {work})")
create = (I[1] - I[0]) / sites / kappa
memo = (I.get(2, I[1]) - I[1]) / sites / kappa
force = (I.get(3, I.get(2, I[1])) - I.get(2, I[1])) / sites / kappa
print(f"per site, in ticks: create {create:.4f} memo {memo:.4f} (per memo site {memo * sites / msites:.4f}) force {force:.4f}")
read = (S - F) / S
c_real = create + force * read
c_prereg = create + memo + force * read
for name, c in (("c_real", c_real), ("c_prereg", c_prereg)):
    print(f"{name} {c:.4f}: net {100 * (unread - c * S) / work:.1f}% of ticks")

# Mode 4 (optional trailing args: <b2 out.log> <rerun ticks>): kappa4 = (I4 - I0) / rerun ticks on the second build, the
# cost of a tick when every build finds its node and the memo is off, an under-estimate, so c over kappa4 reads high.
if len(sys.argv) >= 10:
    b2, rt = sys.argv[8], int(sys.argv[9])
    r2 = {}
    for line in open(b2, encoding="utf-8"):
        p = line.split()
        if len(p) == 6 and p[1] == "mode" and p[3] == "batch":
            r2.setdefault(int(p[2]), []).append(int(p[5]))
    for m in r2:
        mid = median(r2[m])
        drop = [x for x in r2[m] if x < mid / 2]
        if drop:
            print(f"b2 mode {m}: dropped {drop}")
        r2[m] = [x for x in r2[m] if x >= mid / 2]
    J0, J4 = median(r2[0]), median(r2[4])
    k4 = (J4 - J0) / rt
    print(f"b2: mode 0 median {J0:.0f} (b1 {I[0]:.0f}), mode 4 median {J4:.0f}, max/best {max(r2[4]) / min(r2[4]):.5f}")
    print(f"kappa4 {k4:.1f} instructions per rerun tick ({rt} ticks), kappa/kappa4 {kappa / k4:.2f}")
    for name, c in (("c_real", c_real), ("c_prereg", c_prereg)):
        ch = c * kappa / k4
        print(f"{name} over kappa4 {ch:.4f}: net {100 * (unread - ch * S) / work:.1f}% of ticks")
