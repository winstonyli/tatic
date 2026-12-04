"""wc_v: independent N3 recompute for the adversarial check (spike freach3, 2026-12-04). Parses pos.tsv/replay.tsv raw, no wc_load.
Usage: python -P wc_v_n3.py RUN [MAINRUN] < /dev/null. Prints totals, dup counts, level-1 sameness, proof/stmt dup bounds, calibration."""
import os, sys, collections
R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")
run = sys.argv[1]; main = sys.argv[2] if len(sys.argv) > 2 else None
def rep(r):
    return {f[0]: (f[1], int(f[3])) for f in (l.rstrip("\n").split("\t") for l in open(os.path.join(R, r, "replay.tsv")))}
src = collections.defaultdict(dict); sites = collections.defaultdict(dict); stat = collections.defaultdict(dict)
W = collections.defaultdict(lambda: collections.defaultdict(int)); kind = {}
for l in open(os.path.join(R, run, "pos.tsv")):
    f = l.rstrip("\n").split("\t")
    if f[0] == "S":
        h, p = f[1], int(f[2]); src[h][p] = f[3]; sites[h][p] = f[9] if len(f) > 9 else ""; stat[h][p] = f[8] if len(f) > 8 else ""
    elif f[0] == "G": kind[f[1]] = f[2]
    elif f[0] == "P":
        W[f[1]][(int(f[2]), f[3])] += sum(int(x) for x in f[5:11])
rp = rep(run); mp = rep(main) if main else {}
PROOF = {"proof_open", "sim", "sim_whnf", "sim_eq", "prove_real", "prove_glue"}
tot = bp = bs = 0; npos = ndist = ndup = same1 = 0; mism = 0; rows = []
for h in src:
    if kind.get(h) != "Accepted": continue
    w = rp[h][1]; s = sum(W[h].values())
    if s != w: mism += 1
    first = {}; dups = []
    for p in sorted(src[h]):
        if src[h][p] in first: dups.append((p, first[src[h][p]]))
        else: first[src[h][p]] = p
    def l1(p):
        sh = lambda c: src[h].get(int(c), "?")
        sp = sites[h][p].split(";") if sites[h][p] else []
        return (src[h][p], tuple("-" if x == "-" else tuple(sorted(sh(c) for c in x.split(",") if c and int(c) != p)) for x in sp),
                tuple(sorted(sh(c) for c in stat[h][p].split(",") if c and int(c) != p)))
    s1 = sum(1 for p, q in dups if l1(p) == l1(q))
    b_p = sum(v for (p, ph), v in W[h].items() if ph in PROOF and p in {d for d, _ in dups})
    b_s = sum(v for (p, ph), v in W[h].items() if ph == "stmt_real" and p in {d for d, _ in dups})
    tot += w; bp += b_p; bs += b_s; npos += len(src[h]); ndist += len(first); ndup += len(dups); same1 += s1
    rows.append((h, w, len(src[h]), len(dups), b_p, b_s))
print(f"{run}: terms {len(rows)} work {tot/1e6:.2f}M; sum(P)!=replay work in {mism} terms; positions {npos} distinct {ndist} dups {ndup} same-level1 {same1}")
print(f"proof-dup {bp/tot:.4f} proof+stmt {(bp+bs)/tot:.4f}")
for h, w, n, d, a, b in rows: print(f"  {h[:8]} pu={n} dup={d} work={w/1e6:.2f}M proof {a/w:.3f} +stmt {(a+b)/w:.3f}")
if mp:
    both = [r for r in rows if r[0] in mp and mp[r[0]][0] == "Accepted"]
    Ws = sum(r[1] for r in both); Wm = sum(mp[r[0]][1] for r in both); B = sum(r[4] for r in both)
    print(f"calib n={len(both)} measured {Ws/Wm:.4f} pred(proof) {Ws/(Ws-B):.4f}")
    # sums of absolute work saved: measured Ws-Wm vs bound B
    print(f"work spike-main {(Ws-Wm)/1e6:.2f}M vs bound B {B/1e6:.2f}M; terms with dup>0: n={sum(1 for r in both if r[3])}")
    hi = [r for r in both if r[3] and r[3] / r[2] >= .15]
    Ws2 = sum(r[1] for r in hi); Wm2 = sum(mp[r[0]][1] for r in hi); B2 = sum(r[4] for r in hi)
    print(f"dup share>=.15: n={len(hi)} measured {Ws2/Wm2:.4f} pred {Ws2/(Ws2-B2):.4f}  saving measured {(Ws2-Wm2)/Ws2:.3f} bound {B2/Ws2:.3f}")
    for lo, hi_ in ((0, .001), (.001, .1), (.1, .2), (.2, .3), (.3, .5), (.5, 1)):
        s = [r for r in both if lo <= r[3] / r[2] < hi_ and (r[3] or lo == 0)]
        if not s: continue
        a = sum(r[1] for r in s); m = sum(mp[r[0]][1] for r in s); b = sum(r[4] + r[5] for r in s)
        print(f"  dupshare [{lo},{hi_}) n={len(s)} spike {a/1e6:.2f}M main {m/1e6:.2f}M saving(meas) {(a-m)/a:.3f} bound(proof+stmt) {b/a:.3f} medpu {sorted(r[2] for r in s)[len(s)//2]}")
