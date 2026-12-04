"""wb Q3: phase split of gate work. Usage: python -P wb_q3_split.py RUNID [RUNID..] < /dev/null. Joins each run's split.tsv
(hash, verdict, 10 phase works, 8 counters; see tatic-wasm machine/split.rs) with replay.tsv and reach.tsv, checks the
replay work against the recorded 2^21/2^23 runs (determinism), and prints per-term and aggregate shares."""
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wb_join import *

PH = ["other", "clos", "src", "stmt", "stmt_real", "prove_glue", "proof_open", "prove_real", "sim", "check", "sim_whnf", "sim_eq"]
CN = ["real_miss_stmt", "real_hit_stmt", "real_miss_prove", "real_hit_prove", "open_calls", "closed_calls", "cont_miss", "cont_hit"]
rows = load()
NPH = 0
recs = []
for rid in sys.argv[1:]:
    d = os.path.join(R, rid)
    rep = {f[0]: f for f in tsv(d + "/replay.tsv")}
    for f in tsv(d + "/split.tsv"):
        h, kind = f[0], f[1]
        nums = list(map(int, f[2:]))
        r = rows[h]
        rp = rep.get(h)
        nph = {18: 10, 20: 12, 24: 12}[len(nums)]
        shape = nums[nph + 8:] if len(nums) == 24 else [0, 0, 0, 0]
        nums = nums[:nph + 8]
        rec = dict(h=h, kind=kind, ph=nums[:nph] + [0] * (12 - nph), cn=nums[nph:], shape=shape, pu=r["pos_unshared"], ps=r["pos_shared"], sites=r["sites"], size=r["size"],
                   work=int(rp[3]) if rp else None, ms=int(rp[4]) if rp else None, run=rid,
                   ref=(r["w21"] if r["v21"] == "Accepted" else (r["w23"] if r["v23"] == "Accepted" else None)))
        recs.append(rec)
print("terms", len(recs))
bad = [x for x in recs if x["ref"] is not None and x["work"] != x["ref"]]
print("determinism: replay work != recorded work for", len(bad), "of", sum(x["ref"] is not None for x in recs), [(x["h"][:8], x["work"], x["ref"]) for x in bad[:5]])
bad2 = [x for x in recs if x["kind"] != "Over" and sum(x["ph"]) != x["work"]]
print("phase sum != replay work for", len(bad2), [(x["h"][:8], sum(x["ph"]), x["work"]) for x in bad2[:5]])
print()
hdr = f"{'hash':8s} {'pu':>4s} {'sites':>5s} {'work':>9s} " + " ".join(f"{p[:8]:>8s}" for p in PH) + "  | " + " ".join(f"{c[:9]:>9s}" for c in CN)
print(hdr)
for x in sorted(recs, key=lambda x: (x["pu"] or 0)):
    tot = sum(x["ph"]) or 1
    print(f"{x['h'][:8]:8s} {x['pu']:4d} {x['sites']!s:>5s} {tot:9d} " + " ".join(f"{100*p/tot:7.1f}%" for p in x["ph"]) + "  | " + " ".join(f"{c:9d}" for c in x["cn"]))
print("\naggregate share (sum of phase work / sum of total) by group")
def agg(sel, name):
    if not sel: return
    tot = sum(sum(x["ph"]) for x in sel)
    print(f"{name:28s} n={len(sel):2d} total={tot/1e6:8.1f}M " + " ".join(f"{p}={100*sum(x['ph'][i] for x in sel)/tot:.1f}%" for i, p in enumerate(PH) if sum(x['ph'][i] for x in sel)))
agg([x for x in recs if x["kind"] == "Accepted" and x["pu"] >= 40], "Accepted pu>=40")
agg([x for x in recs if x["kind"] == "Accepted" and 5 <= x["pu"] < 40], "Accepted 5<=pu<40")
agg([x for x in recs if x["kind"] == "Accepted" and x["pu"] < 5], "Accepted pu<5")
agg([x for x in recs if x["kind"] == "Over"], "Over budget (to the cap)")
agg([x for x in recs if x["kind"] != "Over"], "all completed")
print("\nper-position cost: phase work / pu for completed terms with pu>=10 (median over terms)")
for i, p in enumerate(PH):
    v = [x["ph"][i] / x["pu"] for x in recs if x["kind"] == "Accepted" and x["pu"] >= 10]
    if v and max(v) > 0: print(f"  {p:11s} med {pct(v,.5):9.0f}  p10 {pct(v,.1):9.0f}  p90 {pct(v,.9):9.0f}")
print("\nreal() and proof_open counts vs positions (completed pu>=10): ratio to pu (median)")
for i, c in enumerate(CN):
    v = [x["cn"][i] / x["pu"] for x in recs if x["kind"] == "Accepted" and x["pu"] >= 10]
    if v: print(f"  {c:16s} med {pct(v,.5):7.2f} p10 {pct(v,.1):7.2f} p90 {pct(v,.9):7.2f}")
