"""wd_q_analyze.py UNSHARED_RUN QUOTIENT_RUN [MAIN_RUN] [--budgets 8388608,2097152]: O4 (freach4, 2026-12-04), the quotient spike's numbers. Reads
<run>/replay.tsv (hash, verdict, reason, work, ms), the quotient arm's quotient.tsv (hash, pu, pq, pq without the occurrence term, cyclic
unshared / re-read / mapped, site sets and static sets where the re-read differs from the mapped ones, members differing from their
representative, status) and, for a cross-check of the positions, both arms' pos.tsv S lines. Prints: verdicts (every term Accepted in the unshared arm that is
not Accepted in the quotient arm, with its reason), positions, gate work per term and in total, how many terms fit under each budget
in each arm, and the ratio against main's shared replay (MAIN_RUN, same format as replay.tsv). Pure python, no stdin."""
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wd_load import R, pct


def rd(run):
    d = {}
    for l in open(os.path.join(R, run, "replay.tsv"), encoding="utf-8"):
        f = l.rstrip("\n").split("\t")
        d[f[0]] = (f[1], f[2], int(f[3]), int(f[4]))
    return d


def qlog(run):
    d = {}
    for l in open(os.path.join(R, run, "quotient.tsv"), encoding="utf-8"):
        f = l.rstrip("\n").split("\t")
        d[f[0]] = dict(pu=int(f[1]), pq=int(f[2]), plain=int(f[3]), cyc0=int(f[4]), cycq=int(f[5]), cycm=int(f[6]), bs=int(f[7]), bst=int(f[8]), bm=int(f[9]), st=f[10])
    return d


def spos(run):
    """positions per term from pos.tsv S lines."""
    d = collections.defaultdict(set)
    p = os.path.join(R, run, "pos.tsv")
    if not os.path.exists(p):
        return {}
    for l in open(p, encoding="utf-8"):
        f = l.split("\t", 4)
        if f[0] == "S":
            d[f[1]].add(int(f[2]))
    return {h: len(s) for h, s in d.items()}


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    budgets = [8388608, 2097152]
    for a in sys.argv[1:]:
        if a.startswith("--budgets="):
            budgets = [int(x) for x in a.split("=")[1].split(",")]
    u, q = args[0], args[1]
    U, Q, L = rd(u), rd(q), qlog(q)
    M = rd(args[2]) if len(args) > 2 else {}
    hs = [h for h in U if h in Q]
    print(f"terms {len(hs)} (unshared run {len(U)}, quotient run {len(Q)})")
    ku, kq = collections.Counter(U[h][0] for h in hs), collections.Counter(Q[h][0] for h in hs)
    print("verdicts unshared", dict(ku), "quotient", dict(kq))
    lost = [h for h in hs if U[h][0] == "Accepted" and Q[h][0] != "Accepted"]
    print("Accepted unshared but not quotient:", len(lost))
    for h in lost:
        print("   ", h[:8], Q[h][0], Q[h][1][:120])
    gained = [h for h in hs if U[h][0] != "Accepted" and Q[h][0] == "Accepted"]
    print("not Accepted unshared but Accepted quotient:", len(gained))
    # quotient construction
    ls = [L[h] for h in hs if h in L]
    print(f"\nquotient log rows {len(ls)}; status", dict(collections.Counter(x["st"] for x in ls)))
    print(f"  cyclic: unshared graph {sum(x['cyc0'] for x in ls)}, quotient re-read {sum(x['cycq'] for x in ls)}, mapped classes {sum(x['cycm'] for x in ls)} terms")
    print(f"  terms where the re-read's site/static sets differ from the mapped ones: {sum(1 for x in ls if x['bs'] or x['bst'])} of {len(ls)} (sites {sum(x['bs'] for x in ls)}, statics {sum(x['bst'] for x in ls)}); members differing from their representative {sum(x['bm'] for x in ls)}")
    PU, PQ, PL = sum(x["pu"] for x in ls), sum(x["pq"] for x in ls), sum(x["plain"] for x in ls)
    print(f"  positions {PU} -> {PQ} ({PQ/PU:.3f}); without the occurrence term in the class {PL}; terms unchanged {sum(1 for x in ls if x['pq'] == x['pu'])}")
    su, sq = spos(u), spos(q)
    if su and sq:
        badu = sum(1 for h in hs if h in L and su.get(h, -1) != L[h]["pu"] + 0 and su.get(h) is not None)
        badq = sum(1 for h in hs if h in L and sq.get(h) is not None and sq[h] != L[h]["pq"])
        print(f"  pos.tsv cross-check (S rows incl. entry vs log, +1): unshared arm differs on {sum(1 for h in hs if h in L and h in su and su[h] != L[h]['pu'] + 1)}, quotient arm on {sum(1 for h in hs if h in L and h in sq and sq[h] != L[h]['pq'] + 1)}")
    # work
    ok = [h for h in hs if U[h][0] == "Accepted" and Q[h][0] == "Accepted"]
    WU, WQ = sum(U[h][2] for h in ok), sum(Q[h][2] for h in ok)
    print(f"\nwork over the {len(ok)} terms Accepted in both: unshared {WU/1e6:.2f} M, quotient {WQ/1e6:.2f} M, ratio {WQ/WU:.4f} (saved {1-WQ/WU:.3f})")
    rs = sorted(Q[h][2] / U[h][2] for h in ok if U[h][2])
    if rs:
        print(f"  per term ratio: min {rs[0]:.3f} p10 {pct(rs,.1):.3f} median {pct(rs,.5):.3f} p90 {pct(rs,.9):.3f} max {rs[-1]:.3f}")
    for b in budgets:
        print(f"  work <= {b} (2^{b.bit_length()-1}): unshared {sum(1 for h in hs if U[h][0]=='Accepted' and U[h][2] <= b)}, quotient {sum(1 for h in hs if Q[h][0]=='Accepted' and Q[h][2] <= b)} of {len(hs)}")
    # by position ratio
    if ls:
        bands = collections.defaultdict(list)
        for h in ok:
            if h in L and L[h]["pu"]:
                r = L[h]["pq"] / L[h]["pu"]
                bands[min(int(r * 5), 4)].append((r, Q[h][2] / U[h][2]))
        print("  by position ratio pq/pu band: n, median pq/pu, median work ratio")
        for k in sorted(bands):
            v = bands[k]
            print(f"    [{k/5:.1f},{(k+1)/5:.1f}) n={len(v)} pq/pu {pct([a for a,_ in v],.5):.3f} work {pct([b for _,b in v],.5):.3f}")
        import math
        xs = [(L[h]["pq"] / L[h]["pu"], Q[h][2] / U[h][2]) for h in ok if h in L and L[h]["pu"]]
        if len(xs) > 2:
            from wd_load import corr
            print(f"  corr(pq/pu, work ratio) {corr([a for a,_ in xs],[b for _,b in xs]):.3f}")
    if M:
        both = [h for h in ok if h in M and M[h][0] == "Accepted"]
        WM = sum(M[h][2] for h in both)
        WUb, WQb = sum(U[h][2] for h in both), sum(Q[h][2] for h in both)
        print(f"\nagainst main's shared replay on {len(both)} terms: main {WM/1e6:.2f} M, unshared {WUb/1e6:.2f} M ({WUb/WM:.4f}), quotient {WQb/1e6:.2f} M ({WQb/WM:.4f}); quotient/unshared {WQb/WUb:.4f}")
        rq = [Q[h][2] / M[h][2] for h in both]
        ru = [U[h][2] / M[h][2] for h in both]
        print(f"  per term quotient/main: median {pct(rq,.5):.3f} p10 {pct(rq,.1):.3f} p90 {pct(rq,.9):.3f} max {max(rq):.3f}; unshared/main median {pct(ru,.5):.3f} p90 {pct(ru,.9):.3f}")
        print(f"  quotient cheaper than main on {sum(1 for x in rq if x < 1)} terms, dearer on {sum(1 for x in rq if x > 1)}")
    print("\nper term (pu pq | work unshared, quotient, ratio):")
    for h in sorted(hs, key=lambda h: L.get(h, {}).get("pu", 0))[:int(os.environ.get("WD_ROWS", "0"))]:
        x = L.get(h, {})
        print(f"  {h[:8]} {x.get('pu','?'):>4} {x.get('pq','?'):>4} | {U[h][2]:>10} {Q[h][2]:>10} {Q[h][2]/U[h][2] if U[h][2] else 0:.3f} {Q[h][0]}")


main()
