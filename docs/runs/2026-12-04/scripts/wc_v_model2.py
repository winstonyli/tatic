"""wc_v: the N3 what-if (doc 45 fit with pu -> count) with count = distinct lambdas vs = distinct deep classes (duplicates that share
the first occurrence's class only). Usage: python -P wc_v_model2.py RUN < /dev/null."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wc_load import *
from wc_n3_dups import analyse
f = lambda p: 25985 + 19660 * p + 256.2 * p * p
pos, rep = load_pos(sys.argv[1]), replay(sys.argv[1])
tot = a = b = 0; big = 0
for h, t in pos.items():
    r = analyse(t); w = rep[h][1]; pu = r["pu"]
    ad = w * f(r["distinct"]) / f(pu); ac = w * f(pu - r["same_deep"]) / f(pu)
    tot += w; a += ad; b += ac
    print(f"{h[:8]} pu={pu} distinct={r['distinct']} classes={pu-r['same_deep']} work {w/1e6:.2f}M -> by-distinct {ad/1e6:.2f}M by-class {ac/1e6:.2f}M (2^23=8.39M)")
print(f"total {tot/1e6:.2f}M by-distinct {a/1e6:.2f}M ({a/tot:.3f}) by-class {b/1e6:.2f}M ({b/tot:.3f})")
