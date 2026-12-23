# e2 b2 compare: reads b2_ctl.tsv, b2_d1.tsv, b2_d2.tsv (E2B rows: name, n, verdict, wat hash, call_indirect, tables, work) from the dir in argv[1]; prints how many of the templates change WAT, verdict, tables, and the work totals.
import sys, os
D = sys.argv[1]
def load(t):
    r = {}
    for l in open(os.path.join(D, f"b2_{t}.tsv"), encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if p[0] == "E2B" and len(p) >= 8: r[p[1]] = p[2:]
    return r
c, d1, d2 = load("ctl"), load("d1"), load("d2")
print("rows", len(c), len(d1), len(d2))
for nm, x in (("d1", d1), ("d2", d2)):
    wat = [k for k in c if c[k][2] != x[k][2]]
    ver = [k for k in c if c[k][1] != x[k][1]]
    tab = [k for k in c if c[k][4] != x[k][4]]
    wk = [k for k in c if c[k][5] != x[k][5]]
    print(nm, "wat changed", len(wat), "verdict changed", len(ver), "tables changed", len(tab), "work changed", len(wk), "wat-changed names", wat[:12], "verdicts", sorted(set(v[1] for v in x.values())))
print("ctl verdicts", sorted(set(v[1] for v in c.values())))
print("ctl max tables", max(int(v[4]) for v in c.values() if v[4] != "-"), "d2 max tables", max(int(v[4]) for v in d2.values() if v[4] != "-"), "d1 max", max(int(v[4]) for v in d1.values() if v[4] != "-"))
print("ctl total work", sum(int(v[5]) for v in c.values() if v[5] != "-"), "d1", sum(int(v[5]) for v in d1.values() if v[5] != "-"), "d2", sum(int(v[5]) for v in d2.values() if v[5] != "-"))
print("templates with call_indirect>0 (ctl)", sum(1 for v in c.values() if v[3] not in ("-", "0")))
