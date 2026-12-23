# a2 slopes: reads icount outputs ic-<cell>-<depth>.txt (UTF-16) in the directory given as argument 1 and prints each cell's
# best and median count, then the slope between consecutive depths of each cell family (retired instructions a level).
import sys, glob, os, statistics as st
D = sys.argv[1]; cells = {}
for f in glob.glob(os.path.join(D, "ic-*.txt")):
    name = os.path.basename(f)[3:-4]; fam, depth = name.rsplit("-", 1)
    rows = [int(p[2]) for p in (l.split("\t") for l in open(f, encoding="utf-16").read().splitlines()) if len(p) == 3 and p[0].isdigit()]
    if rows: cells.setdefault(fam, {})[float(depth)] = rows
print("family depth n best median max/best")
for fam in sorted(cells):
    ds = sorted(cells[fam])
    for d in ds:
        r = cells[fam][d]; print(fam, int(d), len(r), min(r), int(st.median(r)), "%.4f" % (max(r) / min(r)))
    for a, b in zip(ds, ds[1:]):
        print("  slope %s %d..%d best %.2f median %.2f" % (fam, a, b, (min(cells[fam][b]) - min(cells[fam][a])) / (b - a), (st.median(cells[fam][b]) - st.median(cells[fam][a])) / (b - a)))
