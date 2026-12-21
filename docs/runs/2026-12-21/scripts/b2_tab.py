"""b2: the template replays of three builds (before x1, x1, z1) joined row by row; prints the count of each verdict
per build and writes the rows where any build differs in verdict, reason, gate work or module bytes.
Usage: python -P b2_tab.py <templates_h.tsv> <tpl_base.tsv> <tpl_x1.tsv> <tpl_z1.tsv> <out.tsv>"""
import sys, io, collections
names = [l.rstrip('\n').split('\t') for l in io.open(sys.argv[1], encoding='utf-8')]
arms = [[l.rstrip('\r\n').split('\t') for l in io.open(p, encoding='utf-8')] for p in sys.argv[2:5]]
assert all(len(a) == len(names) for a in arms)
cell = lambda r: (r[1] + (':' + r[2] if r[2] else ''), r[3], r[4])
out = []; cnt = [collections.Counter() for _ in arms]; moved = collections.Counter()
for i, (h, name, src) in enumerate(names):
    cs = [cell(a[i]) for a in arms]
    assert all(a[i][0] == h for a in arms)
    for c, k in zip(cnt, cs): c[k[0]] += 1
    if len(set(cs)) > 1:
        out.append([name] + [x for c in cs for x in c] + [src])
        moved[(cs[0][0], cs[1][0], cs[2][0])] += 1
for lab, c in zip(('before x1', 'x1', 'z1'), cnt): print(lab, dict(sorted(c.items())))
for k, n in sorted(moved.items()): print(*k, n, sep='\t')
with io.open(sys.argv[5], 'w', encoding='utf-8', newline='\n') as f:
    f.write('name\tbefore\twork\tbytes\tx1\twork\tbytes\tz1\twork\tbytes\tsource\n')
    for r in out: f.write('\t'.join(r) + '\n')
