"""wc N3 calibration detail. Usage: python -P wc_n3_calib.py RUN MAINREPLAY_RUN < /dev/null. Splits the calibration terms (Accepted on
main and on the spike) by whether they hold duplicate occurrences, and by the dup share of positions; per group the measured work ratio
spike/main (sum of work) beside the ratio predicted by removing the dup positions' attributed work (proof+stmt; deep-class only)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *
from wc_n3_dups import analyse

run, mrun = sys.argv[1], sys.argv[2]
pos, rep, main = load_pos(run), replay(run), replay(mrun)
rows = []
for h, t in pos.items():
    if t.kind == "Accepted" and h in main and main[h][0] == "Accepted":
        a = analyse(t); a["w"], a["wm"] = rep[h][1], main[h][1]; rows.append(a)

def grp(name, s):
    if not s: return
    W, WM = sum(r["w"] for r in s), sum(r["wm"] for r in s)
    B = sum(r["b_proof"] + r["b_stmt"] for r in s); BD = sum(r["b_deep_proof"] + r["b_deep_stmt"] for r in s)
    pr = [r["w"] / (r["w"] - r["b_proof"] - r["b_stmt"]) for r in s]; me = [r["w"] / r["wm"] for r in s]
    print(f"{name:28s} n={len(s):4d} work spike {W/1e6:7.2f}M main {WM/1e6:7.2f}M measured {W/WM:.4f} | pred(all dups) {W/(W-B):.4f} pred(deep) {W/(W-BD):.4f} | per-term mean err {sum(p-m for p,m in zip(pr,me))/len(s):+.4f} | measured-minus-predicted work (spike-main-B) {(W-WM-B)/1e6:+.2f}M")

grp("all", rows)
grp("no duplicates", [r for r in rows if r["ndup"] == 0])
grp("with duplicates", [r for r in rows if r["ndup"] > 0])
for lo, hi in ((0, .05), (.05, .15), (.15, .3), (.3, 1)):
    grp(f"dups/pu in [{lo},{hi})", [r for r in rows if r["ndup"] and lo <= r["ndup"] / r["pu"] < hi])
print("\nterms with duplicates: pu, ndup, measured, predicted (first 25 by dup share)")
for r in sorted([r for r in rows if r["ndup"]], key=lambda r: -r["ndup"] / r["pu"])[:25]:
    print(f"  pu={r['pu']:3d} dup={r['ndup']:3d} same1={r['same1']:3d} deep={r['same_deep']:3d} measured {r['w']/r['wm']:.3f} predicted {r['w']/(r['w']-r['b_proof']-r['b_stmt']):.3f}")
