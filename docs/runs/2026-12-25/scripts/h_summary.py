"""Summary of the "H round" lines of h.txt (zz_h_core_caches; session item m5, 2026-12-25): for each sibling state and neighbour,
the three rounds' medians in microseconds, as all spins (quiet spins, their count). Arg: h.txt."""
import re, sys, collections
cell = re.compile(r'(\d+)us (\w+) (\d+|NaN) \(quiet (\d+|NaN), n (\d+)\)')
t = collections.OrderedDict()
for l in open(sys.argv[1], encoding='utf-8', errors='replace'):
    m = re.match(r'H round (\d) sibling (\w+) neighbour ([^:]+):', l)
    if not m: continue
    for u, p, v, qv, n in cell.findall(l):
        t.setdefault((m.group(2), m.group(3)), collections.OrderedDict()).setdefault((int(u), p), []).append((float(v) / 1000, float(qv) / 1000, int(n)))
for us in (0, 1000, 5000):
    print(f'after {us} us:')
    for (sib, nb), cells in sorted(t.items()):
        print(f'  {sib:8} {nb:12} | ' + ' | '.join(p + ' ' + '  '.join(f'{v:.2f} ({qv:.2f}, {n})' for v, qv, n in cells[(us, p)]) for p in ('lines4p', 'touched', 'call')))
