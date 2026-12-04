"""wc N3: what unsharing costs, from per-position work attribution. Usage: python -P wc_n3_dups.py RUN [MAINREPLAY_RUN] < /dev/null.
For each term of RUN (a spike replay with TATIC_WORK_POS) finds the duplicate occurrences (a position whose lambda source hash
equals an earlier position's), sums the gate work attributed to them (all phases, by position; the proof side = proof_open, sim*,
prove_real, prove_glue; stmt_real is the statement's piece builds), counts how many duplicates have the same class signature as
their first occurrence (level 1: the sites' callee source hashes; deep: recursively, up to position renaming), and, given a main
(shared-module) replay of the same terms, compares predicted ratio W/(W-B) with the measured work ratio spike/main."""
import os, sys, collections, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *

PROOF = {"proof_open", "sim", "sim_whnf", "sim_eq", "prove_real", "prove_glue"}


def sigs(t):
    """Deep class signature by position: (source hash, per site the sorted tuple of callee signatures; statics likewise)."""
    memo = {}

    def go(p):
        if p in memo:
            return memo[p]
        memo[p] = None
        e = t.S[p]
        sites = tuple(None if s is None else tuple(sorted(go(c) for c in s if c in t.S and c != p)) for s in e["sites"])
        st = tuple(sorted(go(c) for c in e["statics"] if c in t.S and c != p))
        memo[p] = (e["src"], sites, st)
        return memo[p]
    return {p: hash(go(p)) for p in t.S}, go


def level1(t, p):
    e = t.S[p]
    sh = lambda c: t.S[c]["src"] if c in t.S else "?"
    return (e["src"], tuple(None if s is None else tuple(sorted(sh(c) for c in s if c != p)) for s in e["sites"]), tuple(sorted(sh(c) for c in e["statics"] if c != p)))


def analyse(t):
    first, dup = {}, []
    for p in sorted(t.S):
        s = t.S[p]["src"]
        if s in first:
            dup.append((p, first[s]))
        else:
            first[s] = p
    sg, _ = sigs(t)
    byp = collections.defaultdict(lambda: collections.defaultdict(int))
    for (p, ph, sb), v in t.P.items():
        byp[p][ph] += sum(v)
    tot = sum(sum(d.values()) for d in byp.values())
    unattr = sum(byp[-1].values())
    b_proof = sum(v for p, _ in dup for ph, v in byp[p].items() if ph in PROOF)
    b_stmt = sum(byp[p].get("stmt_real", 0) for p, _ in dup)
    same1 = sum(1 for p, q in dup if level1(t, p) == level1(t, q))
    same_deep = sum(1 for p, q in dup if sg[p] == sg[q])
    # work of positions that are dups AND same deep signature
    b_deep_proof = sum(v for p, q in dup if sg[p] == sg[q] for ph, v in byp[p].items() if ph in PROOF)
    b_deep_stmt = sum(byp[p].get("stmt_real", 0) for p, q in dup if sg[p] == sg[q])
    proof_tot = sum(v for d in byp.values() for ph, v in d.items() if ph in PROOF)
    check = sum(v for d in byp.values() for ph, v in d.items() if ph == "check")
    return dict(pu=len(t.S), ndup=len(dup), distinct=len(first), same1=same1, same_deep=same_deep, tot=tot, unattr=unattr, check=check, proof_tot=proof_tot,
                b_proof=b_proof, b_stmt=b_stmt, b_deep_proof=b_deep_proof, b_deep_stmt=b_deep_stmt)


if __name__ == "__main__":
    run = sys.argv[1]
    pos = load_pos(run)
    rep = replay(run)
    main = replay(sys.argv[2]) if len(sys.argv) > 2 else {}
    rows = []
    for h, t in pos.items():
        if t.kind != "Accepted" or h not in rep:
            continue
        a = analyse(t)
        a["h"], a["w"] = h, rep[h][1]
        a["wm"] = main[h][1] if h in main and main[h][0] == "Accepted" else None
        rows.append(a)
    print("terms", len(rows), "not Accepted:", sum(1 for t in pos.values() if t.kind != "Accepted"))
    W = sum(r["w"] for r in rows)
    print(f"total work {W/1e6:.2f}M; attributed to a position {sum(r['tot'] for r in rows)/W:.3f}; outside any position (check, closures, glue) {sum(r['unattr'] for r in rows)/W:.3f}; check {sum(r['check'] for r in rows)/W:.3f}")
    for k in ("b_proof", "b_stmt", "b_deep_proof", "b_deep_stmt"):
        print(f"  {k:13s} {sum(r[k] for r in rows)/W:.4f} of total work")
    nd, n1, nk = sum(r["ndup"] for r in rows), sum(r["same1"] for r in rows), sum(r["same_deep"] for r in rows)
    print(f"positions {sum(r['pu'] for r in rows)} distinct lambdas {sum(r['distinct'] for r in rows)} duplicate occurrences {nd}; same level-1 class as first {n1}; same deep class {nk}")
    if main:
        both = [r for r in rows if r["wm"]]
        print(f"\ncalibration on {len(both)} terms Accepted on both; measured work ratio spike/main: total {sum(r['w'] for r in both)/sum(r['wm'] for r in both):.4f}, median {pct([r['w']/r['wm'] for r in both],.5):.3f}")
        for name, key in (("proof dups", ["b_proof"]), ("proof+stmt dups", ["b_proof", "b_stmt"]), ("deep: proof+stmt", ["b_deep_proof", "b_deep_stmt"])):
            pred = [r["w"] / (r["w"] - sum(r[k] for k in key)) for r in both]
            meas = [r["w"] / r["wm"] for r in both]
            err = [p - m for p, m in zip(pred, meas)]
            tp = sum(r["w"] for r in both) / (sum(r["w"] for r in both) - sum(sum(r[k] for k in key) for r in both))
            print(f"  {name:18s} predicted total ratio {tp:.4f} (measured {sum(r['w'] for r in both)/sum(r['wm'] for r in both):.4f}); per term pred-meas: mean {sum(err)/len(err):+.4f} median {pct(err,.5):+.4f} p10 {pct(err,.1):+.3f} p90 {pct(err,.9):+.3f}; corr {corr(pred, meas):.3f}")
        print("\nby measured ratio band: n, median measured, median predicted (proof+stmt)")
        for lo, hi in ((0, .98), (.98, 1.02), (1.02, 1.2), (1.2, 1.5), (1.5, 9)):
            s = [r for r in both if lo <= r["w"] / r["wm"] < hi]
            if s:
                print(f"  [{lo},{hi}) n={len(s)} measured {pct([r['w']/r['wm'] for r in s],.5):.3f} predicted {pct([r['w']/(r['w']-r['b_proof']-r['b_stmt']) for r in s],.5):.3f} dups/pu {pct([r['ndup']/r['pu'] for r in s],.5):.2f}")
    else:
        for r in sorted(rows, key=lambda r: r["pu"]):
            print(f"  {r['h'][:8]} pu={r['pu']:4d} distinct={r['distinct']:4d} dup={r['ndup']:4d} same1={r['same1']:4d} sameDeep={r['same_deep']:4d} work={r['w']/1e6:7.2f}M B_proof={r['b_proof']/r['w']:.3f} B_proof+stmt={(r['b_proof']+r['b_stmt'])/r['w']:.3f} deep={(r['b_deep_proof']+r['b_deep_stmt'])/r['w']:.3f}")
