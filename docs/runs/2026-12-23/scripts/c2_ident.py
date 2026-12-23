# c2_ident.py: row identity between d23_out.txt (older tree, D3 lines) and c2_out.txt (41b082bc, Z3S lines); prints mismatches and the 17-term dossier.
import re, collections
S = "C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/c2/"
D23 = "C:/Users/Winston Li/AppData/Local/claude-runs/tatic/2026-12-21-d23-probe/d23_out.txt"
old = {}; drawidx = {}; pos = 0
for l in open(D23, encoding="utf-8"):
    if l.startswith("D3\t"):
        f = l.rstrip("\n").split("\t")
        pos += 1  # D3's second field is the draw number (duplicates skipped), not the position
        old[pos] = (f[2], f[3], f[4]); drawidx[pos] = int(f[1])
new_src = {}; ev = collections.defaultdict(list); z3t = {}
for l in open(S + "c2_out.txt", encoding="utf-8"):
    l = l.rstrip("\n")
    if l.startswith("Z3S\t"):
        f = l.split("\t", 2); new_src[int(f[1])] = f[2]
    elif l.startswith("Z3E\t"):
        f = l.split("\t", 2); ev[int(f[1])].append(f[2])
    elif l.startswith("Z3T\t"):
        f = l.split("\t"); z3t[int(f[1])] = f[2] if len(f) > 2 else ""
print("old", len(old), "new", len(new_src))
mis = [k for k in old if old[k][2] != new_src.get(k)]
print("source mismatches", len(mis), mis[:10])
print("distinct old", len(set(v[2] for v in old.values())), "distinct new", len(set(new_src.values())))
fam = {}
for i, l in enumerate(open(S + "d23_family.tsv", encoding="utf-8").read().split("\n")[1:]):
    if l:
        f = l.split("\t"); fam[i + 1] = (f[1], f[2], f[3], f[4], f[5] if len(f) > 5 else "")
# older-tree outcome vs tsv outcome consistency
bad = [k for k in old if old[k][0] != ("compiled at " + fam[k][2] if fam[k][0] == "compiled" else fam[k][0]) and old[k][0].split()[0] != fam[k][0]]
print("old D3 outcome vs tsv answer mismatch (rough)", len(bad), bad[:5])
LOST = [23, 229, 328, 846, 1011, 1041, 1124, 1244, 1282, 1476, 1612, 1710, 1908]
GAIN = {519: 1, 914: 1, 675: 2, 1702: 2}
diff = []
for k in sorted(old):
    ds = sum(1 for x in (a.strip() for a in fam[k][4].split("|")) if x and not x.startswith("Outside(Kind)"))
    s = z3t[k].split().count("SKIP")
    if ds != s:
        diff.append((k, ds, s))
print("differing", len(diff), "sum old", sum(d[1] for d in diff), "sum new", sum(d[2] for d in diff))
print("diff idx", [(d[0], d[1] - d[2]) for d in diff])
import json
json.dump({"diff": diff, "ev": {k: ev[k] for k, _, _ in diff}, "src": {k: new_src[k] for k, _, _ in diff},
           "old": {k: [old[k], fam[k]] for k, _, _ in diff}, "z3t": {k: z3t[k] for k, _, _ in diff}},
          open(S + "c2_17.json", "w"), indent=1)
