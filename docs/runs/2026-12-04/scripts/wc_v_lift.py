"""wc_v: does the lift's used-binder count grow with pu? Usage: python -P wc_v_lift.py RUN [RUN..] < /dev/null. From the I lines
(wh_calls wh_in_dag wh_in_max at_calls at_d real_stmt real_prove lift_calls lift_used lift_l ...): per pu band, lift_used/lift_calls,
lift_l/lift_calls, at_calls and at_d per position, and the P-line shift+inst ticks of sub-phases lift and at per lift call / per position."""
import os, sys, collections
R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")
pu = collections.Counter(); I = collections.defaultdict(lambda: [0] * 24); P = collections.defaultdict(lambda: collections.defaultdict(int)); kind = {}
for r in sys.argv[1:]:
    for l in open(os.path.join(R, r, "pos.tsv")):
        f = l.rstrip("\n").split("\t")
        if f[0] == "S": pu[(r, f[1])] += 1
        elif f[0] == "G": kind[(r, f[1])] = f[2]
        elif f[0] == "I" and int(f[2]) >= 0:
            v = I[(r, f[1])]; x = [int(a) for a in f[3:27]]
            for i in (3, 4, 7, 8, 9): v[i] += x[i]
        elif f[0] == "P" and int(f[2]) >= 0:
            P[(r, f[1])][f[4]] += sum(int(a) for a in f[7:9] + f[9:11])  # shift+inst... (cols 5..10 = infer whnf nf conv shift inst)
for lo, hi in ((1, 40), (40, 80), (80, 130), (130, 180), (180, 300)):
    T = [t for t in pu if lo <= pu[t] < hi and kind.get(t) == "Accepted"]
    if not T: continue
    n = sum(pu[t] for t in T); lc = sum(I[t][7] for t in T)
    print(f"pu[{lo},{hi}) terms {len(T)} pos {n}: lift calls/pos {lc/n:.1f} used/call {sum(I[t][8] for t in T)/lc:.2f} l/call {sum(I[t][9] for t in T)/lc:.2f} | at calls/pos {sum(I[t][3] for t in T)/n:.0f} at_d/call {sum(I[t][4] for t in T)/max(1,sum(I[t][3] for t in T)):.1f} | lift ticks/pos {sum(P[t]['lift'] for t in T)/n:.0f} at ticks/pos {sum(P[t]['at'] for t in T)/n:.0f}")
