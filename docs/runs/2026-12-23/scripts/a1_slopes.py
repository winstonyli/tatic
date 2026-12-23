# a1: read the ic-<batch>-<mode>-<d>.txt icount outputs (UTF-16) and print best/median per cell and the per-level slopes between depths.
import glob, os, re, statistics

here = os.path.dirname(os.path.abspath(__file__))
cells = {}
for f in sorted(glob.glob(os.path.join(here, "ic-*-*-*.txt"))):
    m = re.match(r"ic-(\d)-(\w+)-(\d+)\.txt", os.path.basename(f))
    bt, mode, d = int(m[1]), m[2], int(m[3])
    text = open(f, "rb").read().decode("utf-16", errors="replace")
    vals = [int(l.split()[2]) for l in text.splitlines() if re.match(r"^\s*\d+\s+\d+\s+\d+\s*$", l)]
    cells.setdefault((mode, d), []).append((bt, vals))
print("mode depth batch n best median spread(max/best)")
for (mode, d), runs in sorted(cells.items()):
    for bt, v in runs:
        print(mode, d, bt, len(v), min(v), int(statistics.median(v)), round(max(v) / min(v), 5))

def stat(mode, d, how):
    allv = [x for _, v in cells[(mode, d)] for x in v]
    return min(allv) if how == "best" else statistics.median(allv)

print("\nslope = (count(d2) - count(d1)) / (d2 - d1), pooled over both batches")
for mode, pairs in [("off", [(500000, 2000000)]), ("ind", [(500000, 2000000), (2000000, 20000000), (500000, 20000000)])]:
    for d1, d2 in pairs:
        for how in ("best", "median"):
            s = (stat(mode, d2, how) - stat(mode, d1, how)) / (d2 - d1)
            fixed = stat(mode, d1, how) - s * d1
            print(f"{mode} {d1}->{d2} {how}: {s:.2f} instr/level, intercept {fixed/1e6:.1f} M")
for how in ("best", "median"):
    so = (stat("off", 2000000, how) - stat("off", 500000, how)) / 1.5e6
    si = (stat("ind", 2000000, how) - stat("ind", 500000, how)) / 1.5e6
    print(f"difference at 5e5->2e6 ({how}): {so - si:.2f} instr/level; ratio {so/si:.3f}")
