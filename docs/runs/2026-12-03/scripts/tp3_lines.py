# tp3_lines.py (2026-12-03, cleanup throughput survey TP3): the 19.45% under join_search's search closure ($3) split by what the
# sample is doing at the OUTERMOST join frame: the line of the visit closure ($3::$1) it is under (inlined callees are charged to
# the line that called them, so subst_pat's inlined top level is counted at its line), or in join_walk outside the closure
# (by join.rs line of join_walk), or in the search loop itself. Then, per visit-closure line, the innermost callee mix.
# Usage: python -P tp3_lines.py <dir> < /dev/null
import collections, pickle, re, sys

D = sys.argv[1]
P = pickle.load(open(f"{D}/flat.pkl", "rb"))
N, C, L, LC = P["names"], P["chains"], P["locs"], P["lchains"]
tot = len(C)
pct = lambda v: f"{100 * v / tot:6.2f}%"
ln = lambda s: int(s.rsplit(":", 1)[-1]) if s.rsplit(":", 1)[-1].isdigit() else -1
ROOT = {i for i, n in enumerate(N) if n.endswith("join_search::closure$3")}
VISIT = {i for i, n in enumerate(N) if n.endswith("join_search::closure$3::closure$1")}
WALK = {i for i, n in enumerate(N) if n.endswith("join::join_walk")}
src = [l.strip() for l in open("crates/church-bv/src/rewrite/join.rs", encoding="utf-8")]
by, callee, total = collections.Counter(), collections.defaultdict(collections.Counter), 0
for c, lc in zip(C, LC):
    if not ROOT & set(c):
        continue
    total += 1
    kv = [k for k, i in enumerate(c) if i in VISIT]
    if kv:  # outermost visit frame (the closure is not recursive, but join_walk is: take the outermost)
        k = kv[-1]; l = ln(L[lc[k]])
        key = ("visit", l)
        # the callee: the frame just inside the closure frame (inlined or not)
        callee[key][N[c[k - 1]][-48:] if k else "(self)"] += 1
    else:
        kw = [k for k, i in enumerate(c) if i in WALK]
        if kw:
            k = kw[0]  # innermost join_walk frame: what the walk itself is doing
            key = ("walk", ln(L[lc[k]])); callee[key][N[c[k - 1]][-48:] if k else "(self)"] += 1
        else:
            k = next(k for k, i in enumerate(c) if i in ROOT); key = ("loop", ln(L[lc[k]])); callee[key][N[c[k - 1]][-48:] if k else "(self)"] += 1
    by[key] += 1
print(f"under join_search::closure$3: {pct(total)}")
for part in ("visit", "walk", "loop"):
    s = sum(v for (p, _), v in by.items() if p == part)
    print(f"== {part}: {pct(s)}")
    for (p, l), v in sorted(by.items(), key=lambda kv: -kv[1]):
        if p == part and 100 * v / tot >= 0.05:
            print(f"  {pct(v)}  join.rs:{l}  {src[l - 1][:90] if 0 < l <= len(src) else ''}")
            print("          " + "; ".join(f"{a} {100 * b / v:.0f}%" for a, b in callee[(p, l)].most_common(4)))
