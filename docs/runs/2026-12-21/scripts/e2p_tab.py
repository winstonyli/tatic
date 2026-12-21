"""e2 and the p resurvey: (1) from the e2 probe's rows (`E2`, k, written, n, extra, as written, wrapped, typed counts,
source) the table of an entry wrapped to its typed count, without sources; (2) from the per-term dumps of the k1
rerun (idx, outcome, source: main, k1 on main, k1 with the entry wrap) the terms whose outcome moves, with the entry's
root form. Prints the counts. Usage: python -P e2p_tab.py <e2.tsv> <arm0 dump> <arm1 dump> <arm3 dump> <outdir>"""
import sys, io, re, collections
def short(o):
    o = re.sub(r'^declined Outside\((\w+)\)', r'\1', o)
    o = re.sub(r'NotCovered.*cycle.*', 'NotCovered cycle', o)
    o = re.sub(r'NotCovered.*budget.*', 'NotCovered budget', o)
    return re.sub(r'^Accepted.*', 'Accepted', o)
out = sys.argv[5]
c = collections.Counter(); rows = []
for l in io.open(sys.argv[1], encoding='utf-8'):
    f = l.rstrip('\r\n').split('\t')
    a, w = short(f[5]), short(f[6]); c[(a, w)] += 1; rows.append((f[1], f[2], f[3], a, w))
with io.open(out + '/e2_wrap.tsv', 'w', encoding='utf-8', newline='\n') as h:
    h.write('k\twritten\ttyped_at\tas_written\twrapped\n')
    for r in rows: h.write('\t'.join(r) + '\n')
print(len(rows)); [print(*k, n, sep='\t') for k, n in sorted(c.items())]
arms = []
for p in sys.argv[2:5]:
    d = {}
    for l in io.open(p, encoding='utf-8'):
        f = l.rstrip('\r\n').split('\t'); d[f[0]] = (short(f[1]), f[2])
    arms.append(d)
assert all(len(d) == 1918 for d in arms)
t = [collections.Counter(v[0] for v in d.values()) for d in arms]
for k in sorted(set().union(*t)): print(k, *[x[k] for x in t], sep='\t')
m = collections.Counter(); n = 0
with io.open(out + '/p_k1_moved.tsv', 'w', encoding='utf-8', newline='\n') as h:
    h.write('row\troot\tmain\tk1\tk1_wrap\n')
    for i in sorted(arms[0], key=int):
        a, b, w = (d[i][0] for d in arms); root = arms[0][i][1][1:4]
        assert arms[0][i][1] == arms[1][i][1] == arms[2][i][1]
        if a == 'OwnName' or not (a == b == w):
            h.write('\t'.join((i, root, a, b, w)) + '\n'); n += 1
            m[(root, a, b, w)] += 1
print(n); [print(*k, v, sep='\t') for k, v in sorted(m.items())]
