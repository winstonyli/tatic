"""wf_teeth_diff.py RUN_A RUN_B: P1 spike (freach5, 2026-12-04). Compares two libtest runs test by test from <run>/out.log (lines `test NAME ... ok|FAILED|ignored`)
and, for the break cases, line by line (`CASE fixture | mutant => verdict`). Prints the tests whose result differs, and the break
cases whose verdict kind or layer differs (the reason text after ` | ` is compared apart: a reason-only difference is listed as such). Pure python."""
import os, sys, re, collections

R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")


def lines(run):
    p = os.path.join(R, run, "out.log")
    return open(p, encoding="utf-8", errors="replace").read().splitlines()


def tests(ls):
    d = {}
    for l in ls:
        m = re.match(r"^test (\S+) \.\.\. (.*)$", l) if "CASE " not in l else None
        if m:
            d[m.group(1)] = m.group(2).strip()
    return d


def cases(ls):
    d = {}
    for l in ls:
        i = l.find("CASE ")
        if i >= 0 and " => " in l:
            key, _, val = l[i + 5:].partition(" => ")
            d[key] = val.strip() if not key.endswith("| module") else "module"
    return d


def kind(v):
    return v.split(" | ")[0]


a, b = sys.argv[1], sys.argv[2]
la, lb = lines(a), lines(b)
ta, tb = tests(la), tests(lb)
print(f"tests: {a} {len(ta)} ({dict(collections.Counter(ta.values()))}), {b} {len(tb)} ({dict(collections.Counter(tb.values()))})")
for t in sorted(set(ta) | set(tb)):
    if ta.get(t) != tb.get(t):
        print(f"  TEST DIFFERS {t}: {ta.get(t)} -> {tb.get(t)}")
for l in la + lb:
    if l.startswith("test result:"):
        print(" ", l)
ca, cb = cases(la), cases(lb)
if ca or cb:
    print(f"break cases: {len(ca)} / {len(cb)}; by verdict kind A {dict(collections.Counter(kind(v) for v in ca.values()))} B {dict(collections.Counter(kind(v) for v in cb.values()))}")
    for k in sorted(set(ca) | set(cb)):
        va, vb = ca.get(k), cb.get(k)
        if va is None or vb is None or kind(va) != kind(vb):
            print(f"  CASE DIFFERS {k}: {va} -> {vb}")
        elif va != vb:
            print(f"  reason only {k}: {va[:140]} -> {vb[:140]}")
