# c2_matrix_an.py: analyses c2m_all.txt (C2M rows: idx, cfg, n, outcome, events) against d23_family.tsv (older tree) and c2_out.txt (full run Z3T); prints the 2x2 totals and per-term disagreements.
import collections, re
S = "C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/c2/"
rows = collections.defaultdict(dict)
for l in open(S + "c2m_all.txt", encoding="utf-8"):
    if l.startswith("C2M\t"):
        f = l.rstrip("\n").split("\t")
        rows[int(f[1])][f[2]] = (f[3], f[4], f[5] if len(f) > 5 else "")
print("terms", len(rows), "cfg rows", sum(len(v) for v in rows.values()))
def skips(ev): return ev.split().count("SKIP")
def d1(ev): return re.findall(r"D1:(\S+)", ev)
# older tree attempts from d23_family.tsv: "cause>result | cause>result"
fam = {}
for i, l in enumerate(open(S + "d23_family.tsv", encoding="utf-8").read().split("\n")[1:]):
    if l:
        f = l.split("\t"); fam[i + 1] = (f[5] if len(f) > 5 else "")
def old_attempts(k):
    return [a.strip() for a in fam[k].split("|") if a.strip()]
def old_causes(k): return [a.split(">")[0] for a in old_attempts(k)]
def old_elig(k): return sum(1 for c in old_causes(k) if not c.startswith("Outside(Kind)"))
z3t = {}
for l in open(S + "c2_out.txt", encoding="utf-8"):
    if l.startswith("Z3T\t"):
        f = l.rstrip("\n").split("\t"); z3t[int(f[1])] = f[2] if len(f) > 2 else ""
tot = collections.Counter()
for k, v in rows.items():
    for cfg, (n, out, ev) in v.items():
        tot[cfg] += skips(ev)
    tot["OLD_d23"] += old_elig(k)
    tot["FULLRUN_Z3T"] += skips(z3t[k])
print("eligible (SKIP-event) totals:", dict(tot))
# per-term agreement
def agree(name, a, b):
    bad = [k for k in rows if a(k) != b(k)]
    print(f"{name}: {len(rows) - len(bad)} of {len(rows)} terms agree; differ: {bad[:40]}")
    return bad
agree("A_skip vs full-run Z3T (SKIP count)", lambda k: skips(rows[k]["A_skip"][2]), lambda k: skips(z3t[k]))
agree("A_skip vs full-run Z3T (whole event string)", lambda k: rows[k]["A_skip"][2], lambda k: z3t[k])
agree("H_noskip vs d23 older tree (eligible count)", lambda k: skips(rows[k]["H_noskip"][2]), old_elig)
# older tree cause sequence vs H_noskip D1 sequence (all attempts incl Kind): D1 events are logged for every entry that declined at D1
def h_causes(k): return d1(rows[k]["H_noskip"][2])
agree("H_noskip D1-cause sequence vs d23 attempt causes", h_causes, old_causes)
for a, b in [("H_skip", "H_noskip"), ("A_skip", "A_noskip"), ("A_noskip", "H_noskip"), ("A_skip", "H_skip")]:
    agree(f"{a} vs {b} (eligible count)", lambda k, a=a: skips(rows[k][a][2]), lambda k, b=b: skips(rows[k][b][2]))
# outcomes (compile-only) per cfg
oc = collections.Counter()
for k, v in rows.items():
    for cfg, (n, out, ev) in v.items():
        oc[(cfg, out.split()[0])] += 1
print("outcome class counts", sorted(oc.items()))
# the 17
LOST = [23, 229, 328, 846, 1011, 1041, 1124, 1244, 1282, 1476, 1612, 1710, 1908]
GAIN = [519, 914, 675, 1702]
print("--- the 17: eligible counts old(d23) / H_noskip / H_skip / A_noskip / A_skip / full-run")
for k in sorted(LOST + GAIN):
    r = rows[k]
    print(k, "LOST" if k in LOST else "GAIN", old_elig(k), skips(r["H_noskip"][2]), skips(r["H_skip"][2]), skips(r["A_noskip"][2]), skips(r["A_skip"][2]), skips(z3t[k]))
