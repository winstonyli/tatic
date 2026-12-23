# e2 icount slopes: reads icount.ps1 outputs ic-<tag>-<depth>.txt (term t2) and ic2-<tag>-<term>-<depth>.txt (UTF-16) in the dir argv[1]; prints best and median per cell and the slope (retired instructions a level) between each tag's two depths.
import sys, os, re, glob, collections
D = sys.argv[1]; cells = collections.defaultdict(dict)
for f in sorted(glob.glob(os.path.join(D, "ic*-*.txt"))):
    b = os.path.basename(f)[:-4].split("-")
    batch, tag, term, depth = (b[0], b[1], "t2", int(b[2])) if len(b) == 3 else (b[0], b[1], b[2], int(b[3]))
    raw = open(f, "rb").read()
    t = raw.decode("utf-16") if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else raw.decode("utf-8", "replace")
    m = re.search(r"best\s+([\d,]+)\s+median\s+([\d,]+)", t)
    if m: cells[(batch, tag, term)][depth] = tuple(int(x.replace(",", "")) for x in m.groups())
for k in sorted(cells):
    ds = sorted(cells[k])
    for d in ds: print(*k, d, "best", cells[k][d][0], "median", cells[k][d][1])
    if len(ds) == 2:
        lo, hi = ds; n = hi - lo
        print(*k, f"slope best {(cells[k][hi][0]-cells[k][lo][0])/n:.2f} median {(cells[k][hi][1]-cells[k][lo][1])/n:.2f}")
