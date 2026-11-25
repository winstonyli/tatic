"""parts_ab.py: s1 (2026-11-24), two floor_parts.sh runs side by side per arm: held-out misses (MACHINE or NOTPROVED) by
band and by shape (pure boolean, shr1, the rest), plus EXHAUSTED lines (laws that used up the rule budget).
For the survey's falsifier: ABLATE=notsub,notsubl (run 2026-11-24-s1-ablate-notsub) against q1 (2026-11-24-q1-floor-parts).
Run: python -P parts_ab.py <run A> <run B> <arms...> < /dev/null
"""
import collections
import os
import re
import sys

A, B, ARMS = sys.argv[1], sys.argv[2], sys.argv[3:]


def shape(law):
    if "shr1(" in law:
        return "shr1"
    return "rest" if re.search(r"(add|sub|shl1)\(", law) else "bool"


def parts(run, arm):
    c = collections.Counter()
    for s in (1, 2, 3):
        for l in (1, 2, 3):
            for b in (11, 13, 15, 17):
                for line in open(os.path.join(run, arm, f"s{s}_l{l}_{b}.txt"), encoding="utf8", errors="replace"):
                    m = re.match(r"(MACHINE \d+|NOTPROVED|EXHAUSTED)\b ?(.*)", line)
                    if not m:
                        continue
                    if m.group(1) == "EXHAUSTED":
                        c["exhausted"] += 1
                        continue
                    c["M"] += 1
                    c[f"band {b}"] += 1
                    c[shape(m.group(2))] += 1
                    c["machine" if m.group(1).startswith("MACHINE") else "not proved"] += 1
    return c


keys = ["M", "machine", "not proved", "band 11", "band 13", "band 15", "band 17", "bool", "shr1", "rest", "exhausted"]
for arm in ARMS:
    a, b = parts(A, arm), parts(B, arm)
    print(f"{arm}: " + "; ".join(f"{k} {a[k]} -> {b[k]}" for k in keys))
