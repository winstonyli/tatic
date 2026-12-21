"""a2: v3's 164 variant rows on the t4 spike exe (before x1) against the same rows on the spike built on x1: the outcome
of each row (the text before its ` [` or ` {` detail, a divergence count cut) and the rows that moved.
Usage: python -P a2_tab.py <old arm dir> <old glob prefix> <new dir> <new prefix> [out.tsv]"""
import sys, io, glob, re, collections
def rows(d, pre):
    r = {}
    for p in sorted(glob.glob(d + '/' + pre + '?.txt')):
        for l in io.open(p, encoding='utf-8', errors='replace'):
            if l.startswith('SPIKE '):
                f = l.rstrip('\r\n').split('\t')
                o = re.split(r' [\[{(]', f[2])[0]
                r[f[1]] = (o, f[3] if len(f) > 3 else '')
    return r
old, new = rows(sys.argv[1], sys.argv[2]), rows(sys.argv[3], sys.argv[4])
assert old.keys() == new.keys(), (len(old), len(new))
c = collections.Counter(); out = []
for k in old:
    c[(k.split(':')[1], old[k][0], new[k][0])] += 1
    if old[k][0] != new[k][0]: out.append((k, old[k][0], new[k][0], new[k][1]))
for key, n in sorted(c.items()): print(*key, n, sep='\t')
print('rows', len(old), 'moved', len(out))
for r in sorted(out): print(*r[:3], sep='\t')
if len(sys.argv) > 5:
    with io.open(sys.argv[5], 'w', encoding='utf-8', newline='\n') as f:
        f.write('row\tbefore_x1\ton_x1\tsource\n')
        for k in sorted(old, key=lambda k: (int(k.split(':')[0]), k)): f.write('\t'.join((k, old[k][0], new[k][0], new[k][1])) + '\n')
