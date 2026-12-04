"""wb Q4 inputs: writes mainacc.tsv (census-format lines of every hash the baseline census Accepted on main) and allhash.tsv
(every distinct hash, for a shape-only pass at a tiny work budget) under %LOCALAPPDATA%\\claude-runs\\tatic\\wb-inputs."""
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

out = os.path.join(R, "wb-inputs")
os.makedirs(out, exist_ok=True)
acc, allh, seen_a, seen_all = [], [], set(), set()
verdict = collections.defaultdict(set) if False else {}
for l in open(CENSUS, encoding="utf-8"):
    f = l.rstrip("\n").split("\t")
    if f[0] not in seen_all:
        seen_all.add(f[0]); allh.append(l if l.endswith("\n") else l + "\n")
    if f[1] == "Accepted" and f[0] not in seen_a:
        seen_a.add(f[0]); acc.append(l if l.endswith("\n") else l + "\n")
open(os.path.join(out, "mainacc.tsv"), "w", encoding="utf-8", newline="\n").writelines(acc)
open(os.path.join(out, "allhash.tsv"), "w", encoding="utf-8", newline="\n").writelines(allh)
print("mainacc", len(acc), "allhash", len(allh))
