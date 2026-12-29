"""Summarise the separating probe's rows: the step against substitution, each law's firings, and held-out laws."""
import sys, re, collections
cases, log = sys.argv[1], sys.argv[2]
uses = {}
for line in open(cases, encoding="utf-8"):
    if line.startswith("#") or not line.strip(): continue
    name, term = line.rstrip("\n").split("\t")
    words = re.findall(r"[A-Za-z_0-9]+", term)
    for p, v in enumerate([v for v in "xyz" if v in words]): uses[(name, p)] = words.count(v)
step, fire, held = collections.defaultdict(dict), collections.defaultdict(list), collections.defaultdict(list)
for line in open(log, encoding="utf-8"):
    c = line.rstrip("\n").split("\t")
    if c[0] == "STEP": step[(c[2], int(c[3]), c[4])][c[1]] = [int(x) for x in c[5:12]]
    elif c[0] == "FIRE": fire[c[1]].append((int(c[2]), int(c[3]), c[4]))
    elif c[0] == "HELD": held[c[1][0]].append([int(x) for x in c[5:14]])
    elif c[0] == "MINED": print("\t".join(c))
for label, pick in [("all", lambda u: True), ("one use", lambda u: u == 1), ("two or more uses", lambda u: u > 1)]:
    rows = [r for (f, p, g), r in step.items() if pick(uses[(f, p)])]
    tot = lambda form, i: sum(r[form][i] for r in rows)
    print(f"STEP\t{label}\t{len(rows)} compositions")
    for form in ("APPLIED", "SUBST"):
        print(f"\t{form}\ttree: no law {tot(form,0)}, routines' laws {tot(form,1)}, all laws {tot(form,2)}\tmodule instructions: no law {tot(form,3)}, routines' laws {tot(form,4)}, all laws {tot(form,5)}\ttable steps {tot(form,6)}")
    lt = sum(r["SUBST"][3] < r["APPLIED"][3] for r in rows); gt = sum(r["SUBST"][3] > r["APPLIED"][3] for r in rows)
    print(f"\tno law, module instructions: substituted smaller than the let on {lt}, larger on {gt}")
    same = sum(r["SUBST"][5] == r["SUBST"][3] for r in rows); base = sum(r["SUBST"][5] == r["SUBST"][4] for r in rows)
    print(f"\tsubstituted: all laws change nothing against no law on {same}, nothing against the routines' laws on {base}")
for form, laws in fire.items():
    comps = sorted((c for c, _, _ in laws), reverse=True); n = sum(k for _, k, _ in laws)
    b = lambda lo, hi: sum(lo <= c <= hi for c in comps)
    print(f"FIRE\t{form}\t{len(laws)} laws, {n} firings\tfire on no composition {b(0,0)}, on one {b(1,1)}, 2-4 {b(2,4)}, 5-19 {b(5,19)}, 20-99 {b(20,99)}, 100 or more {b(100,10**9)}")
    byn = sorted((k for _, k, _ in laws), reverse=True)
    print(f"\tshare of firings: top 10 laws {sum(byn[:10])/n:.1%}, top 50 {sum(byn[:50])/n:.1%}, top 100 {sum(byn[:100])/n:.1%}")
    for c, k, l in sorted(laws, reverse=True)[:5]: print(f"\t{c} compositions, {k} firings\t{l}")
for split, rows in sorted(held.items()):
    t = [sum(r[i] for r in rows) for i in range(9)]
    keep = lambda a, b, h, n: (n - h) / (n - a) if n != a else float("nan")
    eq = sum(r[6] == r[7] for r in rows); none = sum(r[6] == r[5] for r in rows); gain = sum(r[7] < r[5] for r in rows); got = sum(r[6] < r[5] for r in rows)
    print(f"HELD\t{split}\t{len(rows)} compositions\ttree: no law {t[0]}, routines' laws {t[1]}, held-out laws {t[2]}, all laws {t[3]}\tmodule instructions: no law {t[4]}, routines' laws {t[5]}, held-out laws {t[6]}, all laws {t[7]}")
    print(f"\tof the fall from the routines' laws to all laws, held-out laws keep {keep(t[7],0,t[6],t[5]):.1%} (module instructions), {keep(t[3],0,t[2],t[1]):.1%} (tree)\theld-out equals all laws on {eq}, equals the routines' laws on {none}\tsmaller than under the routines' laws: {got} held-out, {gain} all laws")
