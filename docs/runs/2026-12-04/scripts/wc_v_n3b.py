"""wc_v: splits the N3 dup-position bound by phase, to see how much of it is the position's own simulation (removed if the position
goes) vs piece rebuilds (prove_real/stmt_real: charged to the position whose piece it is, but repeated inside other positions' proofs,
so they move to the first occurrence when callers are merged). Usage: python -P wc_v_n3b.py RUN < /dev/null."""
import os, sys, collections
R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic"); run = sys.argv[1]
src = collections.defaultdict(dict); W = collections.defaultdict(lambda: collections.defaultdict(int)); rp = {}
for l in open(os.path.join(R, run, "pos.tsv")):
    f = l.rstrip("\n").split("\t")
    if f[0] == "S": src[f[1]][int(f[2])] = f[3]
    elif f[0] == "P": W[f[1]][(int(f[2]), f[3])] += sum(int(x) for x in f[5:11])
for l in open(os.path.join(R, run, "replay.tsv")):
    f = l.split("\t"); rp[f[0]] = int(f[3])
tot = sum(rp[h] for h in src); ph = collections.defaultdict(int); allph = collections.defaultdict(int)
for h in src:
    first = set(); dups = set()
    for p in sorted(src[h]):
        (dups if src[h][p] in first else first).add(p) if False else None
        if src[h][p] in {src[h][q] for q in first_ps} if False else False: pass
    seen = set()
    for p in sorted(src[h]):
        if src[h][p] in seen: dups.add(p)
        seen.add(src[h][p])
    for (p, name), v in W[h].items():
        allph[name] += v
        if p in dups: ph[name] += v
print(f"{run} total {tot/1e6:.2f}M; dup-position work by phase (share of total) | all positions' share of total")
for k, v in sorted(ph.items(), key=lambda kv: -kv[1]):
    print(f"  {k:11s} {v/tot:.4f} | {allph[k]/tot:.4f}")
print("sum", sum(ph.values()) / tot)
