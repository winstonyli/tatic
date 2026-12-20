"""Tally the k2 mutant runs into mutants.tsv (a record: paths are the scratch folder of the run)."""
import sys, re, collections, os
sys.path.insert(0, r"C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k2")
from parse import *
S = r"C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k2/"
b = load(S + "base_?.txt")
rows = []
acc = {}
for m in range(1, 8):
    mu = load(S + f"mut{m}_?.txt")
    cnt = collections.Counter()
    sp = collections.Counter()
    for k, v in mu.items():
        c = cat(v["line"])
        if c == "declined-by-compiler" and "Bug" in v["line"]: c = "declined(Bug)"
        base = b[k]; grp = (sub(base["line"]), "caps>0" if caps(base["line"]) else "caps=0")
        cnt[c] += 1; sp[(grp, c)] += 1
        if c == "Accepted": acc.setdefault(m, []).append(k)
    print("MUT", m, dict(cnt))
    for g in sorted(set(g for g, c in sp)): print("   ", g, {c: n for (gg, c), n in sp.items() if gg == g})
    # sample of non-accepted messages
    msgs = collections.Counter(re.sub(r"\d+", "N", v["line"])[:110] for v in mu.values() if cat(v["line"]) != "Accepted")
    for t, n in msgs.most_common(4): print("      ", n, t)
import json; json.dump(acc, open(S + "mut_accepted.json", "w"))
