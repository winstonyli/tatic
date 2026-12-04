"""wc N2: why a statement piece costs more in a larger module. Usage: python -P wc_n2.py RUN [RUN..] < /dev/null (spike replay runs with
TATIC_WORK_POS and TATIC_WORK_SIZES). Prints (1) the phase x sub-phase x kernel-worker split of the work and each cell's quadratic
coefficient in the position count pu, (2) for the two biggest phases (sim_whnf, prove_real+proof_open) and for stmt_real the per-position
work against candidate explaining variables (callee-subtree size, the piece's dag size, instruction count, ...) pooled over positions,
(3) the term-level check: does Sum_k(u + v*x_k) reproduce the phase's pu^2 coefficient."""
import os, sys, collections, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *

terms = {}
for r in sys.argv[1:]:
    terms.update({h: t for h, t in load_pos(r).items() if t.kind == "Accepted" and t.S})
T = list(terms.values())
print("terms (Accepted)", len(T), " pu range", min(t.npos() for t in T), max(t.npos() for t in T), " total work (M)", sum(t.work() for t in T) / 1e6)


def quad(xs, ys):
    X = [[1.0, float(x), float(x) ** 2] for x in xs]
    b = ols(X, ys)
    r2, _ = r2_resid(X, ys, b)
    return b, r2


big = [t for t in T if t.npos() >= 40]
print(f"\n== (1) work by phase / sub-phase / worker: the terms with pu >= 40 ({len(big)}), shares of their total; quadratic coefficient c in cell = a + b*pu + c*pu^2 over all terms")
tot = sum(t.work() for t in big)
cells = collections.defaultdict(lambda: [0] * 6)
for t in big:
    for (p, ph, sb), v in t.P.items():
        for i in range(6):
            cells[(ph, sb)][i] += v[i]
pus = [t.npos() for t in T]
print(f"{'phase':11s} {'sub':5s} {'share':>6s} " + " ".join(f"{k:>6s}" for k in KINDS) + "      c(pu^2)   c share-of-phase")
phase_c = {}
for ph in PHASES:
    cs = {}
    for (p2, sb), v in cells.items():
        if p2 != ph: continue
        ys = [float(sum(sum(vv) for (pp, ph2, sb2), vv in t.P.items() if ph2 == ph and sb2 == sb)) for t in T]
        b, r2 = quad(pus, ys)
        cs[sb] = b[2]
    phase_c[ph] = sum(cs.values())
    for sb in SUBS:
        if (ph, sb) not in cells: continue
        v = cells[(ph, sb)]
        if sum(v) == 0: continue
        print(f"{ph:11s} {sb:5s} {sum(v)/tot:6.3f} " + " ".join(f"{x/tot:6.3f}" for x in v) + f"   {cs[sb]:9.2f}   {cs[sb]/phase_c[ph] if phase_c[ph] else 0:6.2f}")
print("phase c (sum of cells):", {k: round(v, 1) for k, v in phase_c.items() if abs(v) > 0.05})

# per-position rows
rows = []
for t in T:
    rc = t.reach()
    for p, s in t.S.items():
        w = lambda *ph: sum(sum(v) for (pp, ph2, sb), v in t.P.items() if pp == p and ph2 in ph)
        r = dict(h=t.h, p=p, pu=t.npos(), reach=len(rc[p]), ins=s["ins"], ncal=len(s["callees"]), depth=t.info(p, "depth"),
                 bm_dag=t.info(p, "bm_dag"), bs_dag=t.info(p, "bs_dag"), bm0_dag=t.info(p, "bm0_dag"), bs_tree=t.info(p, "bs_tree"), bm_tree=t.info(p, "bm_tree"),
                 sim_whnf=w("sim_whnf"), sim=w("sim"), sim_eq=w("sim_eq"), open=w("proof_open"), proveal=w("prove_real"), stmt=w("stmt_real"), whc=t.info(p, "wh_calls"),
                 steps=t.info(p, "sim_steps"), opens=t.info(p, "open_calls"), reals_p=t.info(p, "real_prove"), reals_s=t.info(p, "real_stmt"), at_d=t.info(p, "at_d"), at_calls=t.info(p, "at_calls"),
                 lift_used=t.info(p, "lift_used"), lift_l=t.info(p, "lift_l"), lift_e_dag=t.info(p, "lift_e_dag"))
        r["reach1"] = r["reach"] + 1
        r["sub_rows"] = t
        rows.append(r)
print("\npositions", len(rows))
SAT_ = 2 ** 64 - 1
for name in ("stmt_real", "prove_real", "proof_open", "sim_whnf"):
    pass
def per_phase(r, name):
    return dict(stmt_real=r["stmt"], prove_real=r["proveal"], proof_open=r["open"], sim_whnf=r["sim_whnf"], sim=r["sim"] + r["sim_whnf"] + r["sim_eq"], rebuild=r["stmt"] + r["proveal"])[name]

CANDS = ["reach1", "bs_dag", "bm_dag", "bm0_dag", "ins", "depth", "ncal", "pu"]
print("\n== (2) per-position work vs candidate explaining variables (pooled over positions): R2 of work_k ~ a + b*x_k, and coefficient b")
for name in ("stmt_real", "prove_real", "sim_whnf", "sim", "proof_open"):
    y = [float(per_phase(r, name)) for r in rows]
    if sum(y) == 0: continue
    out = []
    for cnd in CANDS:
        xs = [float(r[cnd]) for r in rows]
        if max(xs) == 0: continue
        b = ols([[1.0, x] for x in xs], y); r2, _ = r2_resid([[1.0, x] for x in xs], y, b)
        out.append(f"{cnd}: R2={r2:.3f} b={b[1]:.1f}")
    print(f"  {name:10s} " + " | ".join(out))
print("  all-pairs with ins (the piece's own code size):")
for name in ("stmt_real", "prove_real", "sim_whnf"):
    y = [float(per_phase(r, name)) for r in rows]
    for cnd in ("reach1", "bs_dag", "bm_dag", "pu", "depth"):
        X = [[1.0, float(r["ins"]), float(r[cnd])] for r in rows]
        b = ols(X, y); r2, _ = r2_resid(X, y, b)
        print(f"    {name:10s} ~ ins + {cnd:7s}: R2={r2:.3f} coeffs {[round(c, 1) for c in b]}")

print("\n== (3) term level: per-position fit work_k = u + v*x_k pooled; predicted term work = u*pu + v*Sum_k x_k; its pu^2 coefficient over its c actual")
for name in ("stmt_real", "prove_real", "proof_open", "sim_whnf", "sim", "rebuild"):
    ya = {}
    for r in rows:
        ya.setdefault(r["h"], 0)
        ya[r["h"]] += per_phase(r, name)
    y = [float(ya[t.h]) for t in T]
    if sum(y) == 0: continue
    b0, r20 = quad(pus, y)
    line = f"  {name:10s} actual: c={b0[2]:.1f} R2(quad)={r20:.4f};"
    for cnd in ("reach1", "bs_dag", "bm_dag", "ins", "depth"):
        xs = [float(r[cnd]) for r in rows]
        yk = [float(per_phase(r, name)) for r in rows]
        b = ols([[1.0, x] for x in xs], yk)
        pred = collections.defaultdict(float)
        for r, x in zip(rows, xs):
            pred[r["h"]] += b[0] + b[1] * x
        pr = [pred[t.h] for t in T]
        bp, _ = quad(pus, pr)
        rr, _ = r2_resid([[p] for p in pr], y, ols([[p] for p in pr], y)) if False else (corr(pr, y) ** 2, 0)
        line += f" {cnd}: c_pred={bp[2]:.1f} ({bp[2]/b0[2]:.2f} of c) corr2={rr:.3f};" if b0[2] else ""
    print(line)

print("\n== Sum over positions of candidate vs pu (term level): slope of log-log, and Sum_k x_k / pu at pu quantiles")
for cnd in ("reach1", "bs_dag", "bm_dag", "ins", "depth"):
    S = collections.defaultdict(float)
    for r in rows:
        S[r["h"]] += r[cnd]
    pts = [(t.npos(), S[t.h]) for t in T if S[t.h] > 0]
    if len(pts) < 3: continue
    b = ols([[1.0, math.log(p)] for p, s in pts], [math.log(s) for p, s in pts])
    sm = sorted(pts)
    print(f"  Sum {cnd:7s} ~ pu^{b[1]:.2f};  mean per position at smallest/median/largest third: " + "/".join(f"{sum(s/p for p,s in grp)/len(grp):.1f}" for grp in (sm[:len(sm)//3], sm[len(sm)//3:2*len(sm)//3], sm[2*len(sm)//3:])))

print("\n== per-position mean work by candidate bin (all positions): x bin | n | stmt_real | prove_real | sim_whnf (mean per position)")
for cnd in ("reach1", "bs_dag", "pu"):
    xs = sorted(r[cnd] for r in rows)
    qs = [xs[min(len(xs) - 1, int(q * len(xs)))] for q in (0, .2, .4, .6, .8)] + [xs[-1] + 1]
    for lo, hi in zip(qs, qs[1:]):
        s = [r for r in rows if lo <= r[cnd] < hi]
        if not s: continue
        m = lambda n: sum(per_phase(r, n) for r in s) / len(s)
        print(f"  {cnd:7s} [{lo:7d},{hi:7d}) n={len(s):5d} stmt_real {m('stmt_real'):9.0f} prove_real {m('prove_real'):9.0f} sim_whnf {m('sim_whnf'):9.0f}")
