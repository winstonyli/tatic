"""wc N3 model: applies doc 45's fit work = 25985 + 19660 pu + 256.2 pu^2 to each term's distinct-lambda count (pu -> distinct) as a
what-if for a module with one position per distinct lambda. Usage: python -P wc_n3_model.py <pu,distinct,work> triples inline via argv."""
import sys
tot = tm = 0
for a in sys.argv[1:]:
    pu, d, w = map(float, a.split(","))
    f = lambda p: 25985 + 19660 * p + 256.2 * p * p
    tot += w; tm += w * f(d) / f(pu)
print(f"actual {tot/1e6:.2f}M  model-scaled {tm/1e6:.2f}M  ratio {tm/tot:.3f}")
