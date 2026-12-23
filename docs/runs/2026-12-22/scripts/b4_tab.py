# b4 table: reads ic-<batch>-<tree>-<d>.txt (UTF-16 icount output) here, prints per-cell best/median/spread, A/A batch diff, slopes old/new, delta per alloc and its share.
import glob, os, statistics as st
D = os.path.dirname(os.path.abspath(__file__))
cells = {}
for f in glob.glob(os.path.join(D, "ic-*.txt")):
    _, b, t, d = os.path.basename(f)[:-4].split("-")
    rows = []
    for l in open(f, encoding="utf-16").read().splitlines():
        p = l.split("\t")
        if len(p) == 3 and p[0].isdigit():
            rows.append(int(p[2]))
    cells[(int(b), t, int(d))] = rows
ds = [2000000, 8000000, 20000000]
print("batch tree d n best median (med-best)/best max/best")
for k in sorted(cells):
    r = cells[k]; b = min(r); m = st.median(r)
    print(k[0], k[1], k[2], len(r), b, int(m), "%.5f" % ((m - b) / b), "%.5f" % (max(r) / b))
def pool(t, d, mode):
    r = [x for b in (1, 2) for x in cells[(b, t, d)]]
    return min(r) if mode == "best" else st.median(r)
for mode in ("best", "median"):
    print("--", mode, "(both batches pooled)")
    sl = {}
    for t in ("old", "new"):
        v = [pool(t, d, mode) for d in ds]
        s1 = (v[2] - v[0]) / (ds[2] - ds[0]); s2 = (v[1] - v[0]) / (ds[1] - ds[0]); s3 = (v[2] - v[1]) / (ds[2] - ds[1])
        sl[t] = s1
        print(t, v, "slope(2e6..2e7)=%.4f  slope(2e6..8e6)=%.4f  slope(8e6..2e7)=%.4f" % (s1, s2, s3))
    dl = sl["new"] - sl["old"]
    print("delta/alloc=%.4f machine instr; share of old iteration=%.4f; wasm predicted +2 (of ~16->18 alloc)" % (dl, dl / sl["old"]))
print("-- per-batch slopes (best), A/A")
for b in (1, 2):
    for t in ("old", "new"):
        v = [min(cells[(b, t, d)]) for d in ds]
        print(b, t, "%.4f" % ((v[2] - v[0]) / (ds[2] - ds[0])))
