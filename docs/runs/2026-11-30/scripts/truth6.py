"""f1: is each unproved held-out law true? Exhaustive at width 4, 20000 random points at 8 and 64."""
import re, random, sys
def parse(s):
    toks = re.findall(r'-?\d+|\w+|[(),]', s); i = [0]
    def go():
        t = toks[i[0]]; i[0] += 1
        if i[0] < len(toks) and toks[i[0]] == '(':
            i[0] += 1; a = go(); i[0] += 1; b = go(); i[0] += 1; return (t, a, b)
        return t
    return go()
def ev(t, n, env):
    m = (1 << n) - 1
    if isinstance(t, str):
        return env[t] if t in env else int(t) & m
    o, a, b = t; x, y = ev(a, n, env), ev(b, n, env)
    return {'add': (x + y) & m, 'sub': (x - y) & m, 'and': x & y, 'or': x | y, 'xor': x ^ y,
            'shl1': (x << 1) & m, 'shr1': x >> 1, 'lt': int(x < y)}[o]
random.seed(1)
for line in open(sys.argv[1]):
    l, r = (parse(p.strip()) for p in line.split(' = '))
    res = []
    for n in (4,):
        ok = all(ev(l, n, e) == ev(r, n, e) for e in ({'x': a, 'y': b, 'z': c} for a in range(1 << n) for b in range(1 << n) for c in range(1 << n)))
        res.append(f"w{n}:{ok}")
    for n in (8, 64):
        ok = all(ev(l, n, e) == ev(r, n, e) for e in ({v: random.getrandbits(n) for v in "xyz"} for _ in range(20000)))
        res.append(f"w{n}:{ok}")
    print(' '.join(res), '|', line.strip())
