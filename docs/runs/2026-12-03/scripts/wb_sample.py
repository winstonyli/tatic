"""wb: seeded samples for the work-budget runs (spike f-reach, 2026-12-03). Writes census-format tsvs (hash first, term
last) under %LOCALAPPDATA%\\claude-runs\\tatic\\wb-inputs: over12 (12 of the 103 over 2^23, stratified by pos_unshared),
near10 (10 Accepted terms at 1.5M-2.1M work), mid12 (12 completing in (2^21, 2^23]), small16 (16 Accepted spread over
size, for the main-gate comparison). Seed 20261203."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

rng = random.Random(20261203)
rows = load()
R_ = list(rows.values())
out = os.path.join(R, "wb-inputs")
os.makedirs(out, exist_ok=True)

def census_lines(sel):
    keep = {r["hash"] for r in sel}
    seen, lines = set(), []
    for l in open(CENSUS, encoding="utf-8"):
        f = l.rstrip("\n").split("\t")
        if f[0] in keep and f[0] not in seen:
            seen.add(f[0]); lines.append(l if l.endswith("\n") else l + "\n")
    return lines

def strat(pool, key, k):
    pool = sorted(pool, key=key)
    n = len(pool)
    return [pool[min(n - 1, int((i + rng.random()) * n / k))] for i in range(k)]

over = [r for r in R_ if r["v23"] == "NotCovered" and "work budget" in r["why23"]]
sel = {
    "over12": strat(over, lambda r: r["pos_unshared"], 12),
    "near10": strat([r for r in R_ if r["v21"] == "Accepted" and 1.5e6 <= r["w21"] <= 2.1e6], lambda r: r["w21"], 10),
    "mid12": strat([r for r in R_ if r["v21"] != "Accepted" and r["v23"] == "Accepted"], lambda r: r["w23"], 12),
    "small16": strat([r for r in R_ if r["v21"] == "Accepted" and r["base_verdict"] == "Accepted" and r["w21"] > 2e4], lambda r: r["w21"], 16),
}
for name, s in sel.items():
    open(os.path.join(out, name + ".tsv"), "w", encoding="utf-8", newline="\n").writelines(census_lines(s))
    print(name, len(s), "pu:", [r["pos_unshared"] for r in s], "w:", [r.get("w21") if r["v21"] == "Accepted" else r.get("w23") for r in s])
print("outdir", out)
