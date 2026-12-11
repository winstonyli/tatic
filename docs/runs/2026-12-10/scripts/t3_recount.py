"""t3: recount the terms not Accepted at 2^21 in the stage-0 replay (runs 2026-12-03-freach-r21b, -r23), split by the
census verdict on main: 311 call-cycle terms and one over-budget term make the 312. Run from the repo root."""
import os, sys, collections
sys.path.insert(0, "docs/runs/2026-12-03/scripts")
from wb_join import load
rows = list(load().values())
print("rows", len(rows))
c = collections.Counter((r["base_verdict"], r["base_reason"][:24], r.get("v21")) for r in rows)
for k, v in sorted(c.items(), key=lambda x: -x[1]): print(v, k)
over = [r for r in rows if r.get("v21") != "Accepted"]
print("not Accepted at 2^21:", len(over), collections.Counter((r["base_verdict"], r["base_reason"][:24]) for r in over))
fz = "over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs"
print("of them from the block fuzz:", sum(any(fz in t for t in r["tests"]) for r in over))
cyc = [r for r in over if "cycle" in r["base_reason"]]
print("call-cycle ones:", len(cyc), "from the block fuzz:", sum(any(fz in t for t in r["tests"]) for r in cyc))
for r in over:
    if "cycle" not in r["base_reason"]: print("other:", r["base_verdict"], r["base_reason"][:60], r.get("v21"), r.get("why21","")[:60], r.get("v23"), [t[-70:] for t in r["tests"]][:2])
