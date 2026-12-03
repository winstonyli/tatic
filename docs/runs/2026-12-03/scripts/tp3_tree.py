# tp3_tree.py (2026-12-03, cleanup throughput survey TP3): top-down call tree and per-line shares under one frame of tp_flat.py's flat.pkl.
# Usage: python -P tp3_tree.py <dir> tree <frame regex> [min%] [depth] | line <frame regex> <under regex> [n] | leaf <frame regex> <under regex> [n] < /dev/null
import collections, pickle, re, sys

D, mode, *a = sys.argv[1:]
P = pickle.load(open(f"{D}/flat.pkl", "rb"))
N, C, L, LC = P["names"], P["chains"], P["locs"], P["lchains"]
tot = len(C)
fid = lambda pat: {i for i, n in enumerate(N) if re.search(pat, n)}
short = lambda s: re.sub(r"^.*church-bv.src.", "", s).replace("\\", "/")
root = fid(a[0])
sel = []  # (chain root-first, locs root-first) for samples with a frame matching, cut at the outermost match
for c, lc in zip(C, LC):
    pos = [k for k, i in enumerate(c) if i in root]
    if pos:
        k = pos[-1]
        sel.append((c[:k + 1][::-1], lc[:k + 1][::-1]))
print(f"under {a[0]}: {100 * len(sel) / tot:.2f}% of busy ({len(sel)} samples)")
if mode == "tree":
    mn = float(a[1]) if len(a) > 1 else 0.3
    dp = int(a[2]) if len(a) > 2 else 12
    def rec(items, d):
        by = collections.defaultdict(list)
        selfn = 0
        for c, lc in items:
            if d < len(c):
                by[c[d]].append((c, lc))
            else:
                selfn += 1
        if selfn and 100 * selfn / tot >= mn:
            print(" " * d + f"{100 * selfn / tot:6.2f}%  (self)")
        for i, v in sorted(by.items(), key=lambda kv: -len(kv[1])):
            if 100 * len(v) / tot < mn:
                break
            print(" " * d + f"{100 * len(v) / tot:6.2f}%  {N[i][:100]}")
            if d + 1 < dp:
                rec(v, d + 1)
    rec(sel, 1)
elif mode == "line":  # lines of the frames matching <under regex>, charged where the sample is under that frame
    u = fid(a[1]); n = int(a[2]) if len(a) > 2 else 25
    by = collections.Counter()
    for c, lc in sel:
        pos = [k for k, i in enumerate(c) if i in u]
        if pos:
            by[short(L[lc[pos[-1]]])] += 1  # the innermost match: its line, with whatever it called charged there
    for k, v in by.most_common(n):
        print(f"{100 * v / tot:6.2f}%  {k}")
elif mode == "leaf":  # leaf-frame functions and their lines within samples under <under regex>
    u = fid(a[1]); n = int(a[2]) if len(a) > 2 else 25
    by = collections.Counter()
    for c, lc in sel:
        if u & set(c):
            by[N[c[-1]][:60] + "  @ " + short(L[lc[-1]])] += 1
    for k, v in by.most_common(n):
        print(f"{100 * v / tot:6.2f}%  {k}")
