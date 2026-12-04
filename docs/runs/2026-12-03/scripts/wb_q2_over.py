"""wb Q2: work needed by the sampled over-2^23 terms. Usage: python -P wb_q2_over.py RUNID [RUNID..] < /dev/null. Prints, per
term of each run's replay.tsv: unshared positions, sites, verdict, work, ms, ms per M work, and the work the
all-completed quadratic fit (work = a + b*pu + c*pu^2 over terms that finished within 2^23) predicted."""
import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

rows = load()
done = [r for r in rows.values() if r["v21"] == "Accepted" or r["v23"] == "Accepted"]
for r in done:
    r["w"] = r["w21"] if r["v21"] == "Accepted" else r["w23"]
fitp = [r for r in done if r["pos_unshared"]]
X = [[1.0, float(r["pos_unshared"]), float(r["pos_unshared"]) ** 2] for r in fitp]
b = ols(X, [float(r["w"]) for r in fitp])
print("quadratic fit on completed-within-2^23 terms: w = %.0f + %.0f*pu + %.1f*pu^2" % tuple(b))
tot = []
for rid in sys.argv[1:]:
    rep = tsv(os.path.join(R, rid, "replay.tsv"))
    run = open(os.path.join(R, rid, "run.json")).read()
    import re
    pk = re.search(r'"peak_commit_mb":\s*(\d+)', run)
    print(f"\nrun {rid}  peak_commit_mb={pk.group(1) if pk else '?'}")
    print("hash      pu sites  verdict     work(M)   ms      ms/Mwork  predicted(M)  actual/pred")
    for f in sorted(rep, key=lambda f: rows[f[0]]["pos_unshared"]):
        r = rows[f[0]]; w = int(f[3]); ms = int(f[4])
        pred = b[0] + b[1] * r["pos_unshared"] + b[2] * r["pos_unshared"] ** 2
        print(f"{f[0][:8]} {r['pos_unshared']:4d} {r['sites']:4d}  {f[1]+('(over)' if 'work budget' in f[2] else ''):14s} {w/1e6:7.2f} {ms:8d} {ms/(w/1e6):9.0f} {pred/1e6:9.2f} {w/pred:8.2f}")
        tot.append((r["pos_unshared"], w, ms))
if tot:
    print("\nlargest time", max(t[2] for t in tot) / 1000, "s; largest work", max(t[1] for t in tot) / 1e6, "M")
