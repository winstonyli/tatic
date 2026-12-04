"""wc N2b: the piece cost per position, stmt_real and prove_real split by sub-phase (at, lift) against the module's size and the
piece's own size. Usage: python -P wc_n2b.py RUN [RUN..] < /dev/null (runs with TATIC_WORK_POS, TATIC_WORK_SIZES for the dag sizes).
Per position: ticks in `at` (shift of a mark moved under binders) and `lift` (lambda-lift of bm), per rebuild for prove_real; then
OLS of each on pu (module positions), the piece's pre-lift dag, instruction count, callee count, lift_used, lift_l."""
import os, sys, collections, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *

T = []
for r in sys.argv[1:]:
    T += [t for t in load_pos(r).values() if t.kind == "Accepted" and t.S]
rows = []
for t in T:
    for p, s in t.S.items():
        g = lambda ph, sb: sum(v[4] + v[5] for (pp, ph2, sb2), v in t.P.items() if pp == p and ph2 == ph and sb2 == sb)
        gk = lambda ph, sb, k: sum(v[KINDS.index(k)] for (pp, ph2, sb2), v in t.P.items() if pp == p and ph2 == ph and sb2 == sb)
        rows.append(dict(pu=t.npos(), ins=s["ins"], ncal=len(s["callees"]), bm0=t.info(p, "bm0_dag"), bm=t.info(p, "bm_dag"), bs=t.info(p, "bs_dag"),
                         lu=t.info(p, "lift_used"), ll=t.info(p, "lift_l"), lc=t.info(p, "lift_calls"), led=t.info(p, "lift_e_dag"), atc=t.info(p, "at_calls"), atd=t.info(p, "at_d"),
                         s_at=g("stmt_real", "at"), s_lift=g("stmt_real", "lift"), p_at=g("prove_real", "at"), p_lift=g("prove_real", "lift"),
                         s_lift_sh=gk("stmt_real", "lift", "shift"), s_lift_in=gk("stmt_real", "lift", "inst"),
                         rp=t.info(p, "real_prove"), rs=t.info(p, "real_stmt"), reach=len(t.reach()[p]) if False else 0, h=t.h, p=p))
print("positions", len(rows), "terms", len(T))
def fit(name, y, cols, rows):
    X = [[1.0] + [float(r[c]) for c in cols] for r in rows]
    b = ols(X, y); r2, _ = r2_resid(X, y, b)
    print(f"  {name:12s} ~ {'+'.join(cols):28s} R2={r2:.3f} coeffs {[round(c, 2) for c in b]}")
for name in ("s_at", "s_lift", "p_at", "p_lift"):
    print(name, "mean per position", round(sum(r[name] for r in rows) / len(rows)), " ; by pu tercile:", [round(sum(r[name] for r in g) / len(g)) for g in (lambda s: (s[:len(s)//3], s[len(s)//3:2*len(s)//3], s[2*len(s)//3:]))(sorted(rows, key=lambda r: r["pu"]))])
    y = [float(r[name]) for r in rows]
    for cols in (["pu"], ["bm0"], ["ins"], ["lu"], ["ll"], ["led"], ["pu", "bm0"], ["pu", "ins"], ["pu", "ll"], ["pu", "bm0", "ins", "ncal"]):
        if max(float(r[cols[0]]) for r in rows) > 0: fit(name, y, cols, rows)
print("\nper rebuild (prove_real work / real_prove) by pu tercile:", [round(sum(r["p_at"] + r["p_lift"] for r in g) / max(1, sum(r["rp"] for r in g))) for g in (lambda s: (s[:len(s)//3], s[len(s)//3:2*len(s)//3], s[2*len(s)//3:]))(sorted(rows, key=lambda r: r["pu"]))])
print("lift_used per lift call, lift_l per lift call, lift_e_dag per lift call by pu tercile:")
for g in (lambda s: (s[:len(s)//3], s[len(s)//3:2*len(s)//3], s[2*len(s)//3:]))(sorted(rows, key=lambda r: r["pu"])):
    lc = max(1, sum(r["lc"] for r in g))
    print("  pu", min(r["pu"] for r in g), max(r["pu"] for r in g), "used", round(sum(r["lu"] for r in g) / lc, 2), "l", round(sum(r["ll"] for r in g) / lc, 2), "e_dag", round(sum(r["led"] for r in g) / lc), " at_calls/pos", round(sum(r["atc"] for r in g) / len(g), 1), " at_d/call", round(sum(r["atd"] for r in g) / max(1, sum(r["atc"] for r in g)), 1), " ticks stmt_at/at-call", round(sum(r["s_at"] for r in g) / max(1, sum(r["atc"] for r in g)), 2))
