# tp3_growth.py (2026-12-03, cleanup throughput survey TP3): the growth cost (table rehash, Vec grow, allocator) under join_search's
# search closure ($3), by the join.rs line of the outermost join frame it happens under (visit closure line, or join_walk line).
# Usage: python -P tp3_growth.py <dir> < /dev/null
import collections, pickle, re, sys

D = sys.argv[1]
P = pickle.load(open(f"{D}/flat.pkl", "rb"))
N, C, L, LC = P["names"], P["chains"], P["locs"], P["lchains"]
tot = len(C)
ROOT = {i for i, n in enumerate(N) if n.endswith("join_search::closure$3")}
VISIT = {i for i, n in enumerate(N) if n.endswith("join_search::closure$3::closure$1")}
WALK = {i for i, n in enumerate(N) if n.endswith("join::join_walk")}
GROW = {"table rehash": re.compile(r"reserve_rehash|resize_inner"), "Vec grow": re.compile(r"RawVec.*grow|finish_grow|grow_one|grow_amortized"), "allocator leaf": re.compile(r"^(mi_|_mi_)|mi_theap")}
ln = lambda s: int(s.rsplit(":", 1)[-1]) if s.rsplit(":", 1)[-1].isdigit() else -1
by = collections.Counter()
for c, lc in zip(C, LC):
    if not ROOT & set(c):
        continue
    kv = [k for k, i in enumerate(c) if i in VISIT]
    if kv:
        where = ("visit", ln(L[lc[kv[-1]]]))
    else:
        kw = [k for k, i in enumerate(c) if i in WALK]
        where = ("walk", ln(L[lc[kw[0]]])) if kw else ("loop", 0)
    for g, rx in GROW.items():
        if any(rx.search(N[i]) for i in c):
            by[(g, where)] += 1
for (g, w), v in sorted(by.items(), key=lambda kv: (kv[0][0], -kv[1])):
    if 100 * v / tot >= 0.05:
        print(f"{100 * v / tot:6.2f}%  {g:15s} join.rs:{w[1]} ({w[0]})")
