"""Join the h1 probe's APPLIED and SUBST rows per composition; split by how often f uses the parameter."""
import sys, re, collections
cases, log = sys.argv[1], sys.argv[2]
uses = {}
for line in open(cases, encoding="utf-8"):
    if line.startswith("#") or not line.strip(): continue
    name, term = line.rstrip("\n").split("\t")
    words = re.findall(r"[A-Za-z_0-9]+", term)
    vs = [v for v in "xyz" if v in words]
    for p, v in enumerate(vs): uses[(name, p)] = words.count(v)
rows = collections.defaultdict(dict)
for line in open(log, encoding="utf-8", errors="replace"):
    c = line.rstrip("\n").split("\t")
    if c[0] == "COMP": rows[(c[2], int(c[3]), c[4])][c[1]] = [int(x) for x in c[5:11]]
for label, pick in [("all", lambda u: True), ("one use", lambda u: u == 1), ("two or more uses", lambda u: u > 1)]:
    n = a = s = lt = gt = gain = loss = best = sparts = 0
    for (f, p, g), r in rows.items():
        if not pick(uses[(f, p)]): continue
        ai, si = r["APPLIED"][5], r["SUBST"][5]
        n += 1; a += ai; s += si; best += min(ai, si); sparts += r["SUBST"][4]
        if si < ai: lt += 1; gain += ai - si
        elif si > ai: gt += 1; loss += si - ai
    print(f"{label}\t{n} compositions\tmodule instructions: let-bound whole {a}, substituted parts {sparts}, substituted whole {s}, smaller of the two wholes {best}\tsubstituted smaller on {lt} (by {gain}), larger on {gt} (by {loss})")
