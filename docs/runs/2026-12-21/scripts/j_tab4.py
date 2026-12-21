"""j4: reads <scratch>/j/count_<exe>_<arm>_<batch>.txt (icount.ps1 output) into j4_counts.tsv and prints best counts, ratios and the A/A spread.
Usage: python -P j_tab4.py <dir>"""
import sys, re, glob, os, collections, io
D = sys.argv[1]
rows = []
for f in sorted(glob.glob(D + '/count_*.txt')):
    e, a, b = os.path.basename(f)[6:-4].split('_')
    t = io.open(f, encoding='utf-8', errors='replace').read()
    m = re.search(r'n (\d+)\s+best ([\d,]+)\s+median ([\d,]+)\s+\(median-best\)/best ([\d.]+)\s+max/best ([\d.]+)', t)
    if not m: print('no result', f); continue
    rows.append((e, a, int(b), int(m.group(1)), int(m.group(2).replace(',', '')), int(m.group(3).replace(',', '')), float(m.group(4)), float(m.group(5))))
with io.open(D + '/j4_counts.tsv', 'w', encoding='utf-8', newline='\n') as h:
    h.write('exe\tarm\tbatch\truns\tbest\tmedian\tmedian_over_best\tmax_over_best\n')
    for r in rows: h.write('\t'.join(map(str, r)) + '\n')
best = collections.defaultdict(list)
for r in rows: best[(r[0], r[1])].append(r[4])
B = {k: min(v) for k, v in best.items()}
z = {e: B[(e, 'z')] for e in ('on', 'off')}
print('arm (exe): best of 6, batch bests, net of its exe\'s z arm (generate+parse only)')
for k in sorted(B): print(k, B[k], best[k], 'net', B[k] - z[k[0]], 'A/A spread between batch bests %.5f' % (max(best[k]) / min(best[k]) - 1))
net = lambda k: B[k] - z[k[0]]
print('ratios, raw / net of z:')
for lab, num, den in (('b/a (two sources vs today)', ('on', 'b'), ('on', 'a')), ('c/a (one source vs today)', ('on', 'c'), ('on', 'a')), ('c/b', ('on', 'c'), ('on', 'b')), ('d/a (b without the second attempt vs today)', ('off', 'b'), ('on', 'a')), ('d/b', ('off', 'b'), ('on', 'b')), ('off a/on a', ('off', 'a'), ('on', 'a'))):
    print(lab, '%.4f' % (B[num] / B[den]), '%.4f' % (net(num) / net(den)))
