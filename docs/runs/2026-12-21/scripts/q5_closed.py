"""Check each Ok result in q5_wrap.tsv and q5_gridA.tsv against the closed form of its term. Usage: python -P q5_closed.py <tsv>..."""
import sys, re
F = {0: lambda x: x*(x+1), 1: lambda x: 2*x, 2: lambda x: 3*x, 3: lambda x: x*(x+1)//2, 4: lambda x: 2*(x*(x+1)//2)+ 0, 10: lambda x: 2*x*(x+1), 11: lambda x: x}
bad = ok = 0
for p in sys.argv[1:]:
    for l in list(open(p))[1:]:
        f = l.rstrip('\n').split('\t'); t, d = int(f[0]), int(f[1]); m = re.match(r'Ok\((-?\d+)\)', f[5])
        if not m or t not in F: continue
        want = F[t](d)
        if int(m[1]) == want: ok += 1
        else: bad += 1; print('MISMATCH', t, d, f[2], m[1], want)
print('ok', ok, 'mismatch', bad)
