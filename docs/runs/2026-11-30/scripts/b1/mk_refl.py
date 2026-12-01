"""Point 7 probe: which shipped rules convert once each word is mk(a_0..a_{n-1}) of free Bool0 bits (only product eta needed)?"""
import sys
import kern as K, church as ch
from kern import L, ap, V, build
rules = ch.RULES.load_rules()
for n in [int(a) for a in sys.argv[1].split(',')]:
    opaque, mk = [], []
    for nm, l, r in rules:
        ok1, _ = ch.refl_check(l, r, n)
        K.reset(); ch.G[0] = ch.BoolGates()
        k = max(ch.RULES.nvars(l) | ch.RULES.nvars(r) | {0}) + 1
        bits = [[V() for _ in range(n)] for _ in range(k)]
        words = [L((lambda bs: lambda C, kk: ap(kk, *bs))(bs), 2) for bs in bits]
        ctx = [b for bs in bits for b in bs]
        o = ch.ops(n)
        ok2 = K.def_eq(build(ch.eval_term(l, n, o, words), ctx), build(ch.eval_term(r, n, o, words), ctx))
        if ok1: opaque.append(nm)
        if ok2: mk.append(nm)
    print(f"n={n} opaque-word Refl: {len(opaque)}  mk-of-free-bits Refl: {len(mk)}")
    print("  gained:", sorted(set(mk) - set(opaque)), " lost:", sorted(set(opaque) - set(mk)), flush=True)
