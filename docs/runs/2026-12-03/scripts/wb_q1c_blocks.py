"""wb Q1c: the generator behind the over-budget terms. Parses each printed term, counts over-application blocks (an `if`
whose two arms are both lambdas, the `gen_over_application_block` shape in crates/tatic/tests/compile_fuzz.rs) and their
nesting depth, and fits work on them. Prints by-generator over-budget rates and by-block-count tables."""
import os, sys, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
from wb_join import *
import re

def parse(s):
    toks = re.findall(r"[()]|[^\s()]+", s)
    i = 0
    def rd():
        nonlocal i
        t = toks[i]; i += 1
        if t == "(":
            out = []
            while toks[i] != ")":
                out.append(rd())
            i += 1
            return out
        return t
    return rd()

def is_lam(x): return isinstance(x, list) and x and x[0] in ("lam", "rec")

def blocks(x, depth=0, acc=None):
    """acc: [n_blocks, max_nest]; a block is (if c LAM LAM); nesting counts blocks enclosing it."""
    if not isinstance(x, list):
        return
    nd = depth
    if x and x[0] == "if" and len(x) == 4 and is_lam(x[2]) and is_lam(x[3]):
        acc[0] += 1
        nd = depth + 1
        acc[1] = max(acc[1], nd)
    for y in x:
        blocks(y, nd, acc)

rows = load()
for r in rows.values():
    a = [0, 0]
    blocks(parse(r["term"]), 0, a)
    r["blocks"], r["bnest"] = a
    r["w"] = r["w21"] if r["v21"] == "Accepted" else (r["w23"] if r["v23"] == "Accepted" else None)
R_ = list(rows.values())
print("terms with >=1 block:", sum(r["blocks"] > 0 for r in R_), "of", len(R_))
gen = lambda r: r["tests"][0].rsplit("::", 1)[0][:44]
print("\nblocks and block nest depth vs outcome (all terms)")
print("outcome         n   blocks med/max   bnest med/max   pu med/max")
for name, sel in (("accepted<=2^21", [r for r in R_ if r["v21"] == "Accepted"]), ("done 2^21..23", [r for r in R_ if r["v21"] != "Accepted" and r["v23"] == "Accepted"]), ("over 2^23", [r for r in R_ if r["w"] is None])):
    print(f"{name:14s} {len(sel):4d}   {pct([r['blocks'] for r in sel],.5)}/{max(r['blocks'] for r in sel)}          {pct([r['bnest'] for r in sel],.5)}/{max(r['bnest'] for r in sel)}       {pct([r['pos_unshared'] for r in sel],.5)}/{max(r['pos_unshared'] for r in sel)}")
print("\nrate of >2^21 and >2^23 by block nest depth")
by = collections.defaultdict(lambda: [0, 0, 0])
for r in R_:
    b = by[r["bnest"]]; b[0] += 1; b[1] += r["v21"] != "Accepted"; b[2] += r["w"] is None
for k in sorted(by): print(f"  nest {k}: n={by[k][0]:4d} over21={by[k][1]:4d} over23={by[k][2]:4d}")
print("\nrate by block count")
by = collections.defaultdict(lambda: [0, 0, 0])
for r in R_:
    k = min(r["blocks"], 40) // 5 * 5
    b = by[k]; b[0] += 1; b[1] += r["v21"] != "Accepted"; b[2] += r["w"] is None
for k in sorted(by): print(f"  blocks {k}-{k+4}: n={by[k][0]:4d} over21={by[k][1]:4d} over23={by[k][2]:4d}")
print("\nper generator: n, over21, over23, mean blocks")
by = collections.defaultdict(list)
for r in R_: by[gen(r)].append(r)
for g, rs in sorted(by.items(), key=lambda kv: -len(kv[1])):
    if len(rs) >= 3:
        print(f"  {g:44s} n={len(rs):4d} over21={sum(r['v21']!='Accepted' for r in rs):4d} over23={sum(r['w'] is None for r in rs):4d} blocks mean={sum(r['blocks'] for r in rs)/len(rs):.1f}")
# work fit on blocks
done = [r for r in R_ if r["w"] and r["blocks"] > 0 and r["pos_unshared"]]
def fit(feats):
    X = [[1.0] + [math.log(r[f]) for f in feats] for r in done]; y = [math.log(r["w"]) for r in done]
    b = ols(X, y); r2, res = r2_resid(X, y, b)
    print("fit work~", feats, "n", len(done), "R2 %.3f" % r2, [round(c, 3) for c in b])
fit(["blocks"]); fit(["pos_unshared"]); fit(["blocks", "pos_unshared"])
print("pos_unshared per block (completed, blocks>0) quantiles", [round(pct([r['pos_unshared']/r['blocks'] for r in done], q), 2) for q in (.1, .5, .9)])
print("pos_unshared per block (over 2^23) quantiles", [round(pct([r['pos_unshared']/r['blocks'] for r in R_ if r['w'] is None], q), 2) for q in (.1, .5, .9)])
# a hash may be listed under several tests: every test that lists an over-budget hash
c = collections.Counter(); multi = 0
for r in R_:
    if r["w"] is None:
        ts = {t.rsplit("::", 1)[0][:44] for t in r["tests"]}
        multi += len(ts) > 1
        c.update(ts)
print("\ntests listing an over-2^23 hash (any listing):", dict(c), "hashes listed under >1 test module:", multi)
c = collections.Counter()
for r in R_:
    if r["v21"] != "Accepted": c.update({t.rsplit("::", 1)[0][:44] for t in r["tests"]})
print("tests listing an over-2^21 hash:", dict(c))
