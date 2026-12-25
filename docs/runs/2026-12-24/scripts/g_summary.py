"""Summary of the "G round" and "G pages round" lines of g.txt (zz_g_neighbour_kinds, zz_g_b_pages_and_length; session item k3, 2026-12-24):
each neighbour arm's median beside the no-neighbour arm just before it, in microseconds. Arg: g.txt."""
import re, sys, collections
cell = re.compile(r'(\d+)us (\w+) (\d+|NaN) \(quiet (\d+|NaN), n (\d+)\)')
def parse(l):
    return {(int(u), p): (float(v) / 1000, float(qv) / 1000, int(n)) for u, p, v, qv, n in cell.findall(l)}
kinds = collections.OrderedDict(); pages = collections.OrderedDict(); prev = {}
for l in open(sys.argv[1], encoding='utf-8', errors='replace'):
    m = re.match(r'G round (\d) (held|free) ([^:]+):', l)
    if m:
        r, hold, name = m.groups(); c = parse(l)
        if name == 'none': prev[hold] = c
        else: kinds.setdefault((hold, name), []).append((c, prev[hold]))
    m = re.match(r'G pages round (\d) ([^:]+):', l)
    if m:
        r, name = m.groups(); c = parse(l)
        if name == 'none': prev['p'] = c; pages.setdefault('none', []).append((c, c))
        else: pages.setdefault(name, []).append((c, prev['p']))
def row(pairs, key, quiet=False):
    k = 1 if quiet else 0
    return '  '.join(f'{a[key][k]:.2f}/{b[key][k]:.2f}' for a, b in pairs if key in a)
if kinds:
    print('kinds run: arm/none-before, one pair a round')
    for (hold, name), pairs in kinds.items():
        print(f'{hold:4} {name:14} | reg 0us {row(pairs, (0, "reg"))} | reg 1ms {row(pairs, (1000, "reg"))} | lines4p 0us {row(pairs, (0, "lines4p"))} | lines4p 1ms {row(pairs, (1000, "lines4p"))} | quiet {row(pairs, (1000, "lines4p"), True)} | call 0us {row(pairs, (0, "call"))} | call 1ms {row(pairs, (1000, "call"))} | quiet {row(pairs, (1000, "call"), True)}')
if pages:
    print('pages run: arm/none-before (none rows: the arm itself twice)')
    for name, pairs in pages.items():
        for us in (0, 1000, 20000):
            print(f'{name:14} {us:5}us | ' + ' | '.join(f'{p} {row(pairs, (us, p))}' for p in ('lines4p', 'lines64p', 'lines256p', 'call')))
        print(f'{name:14} 1000us quiet | ' + ' | '.join(f'{p} {row(pairs, (1000, p), True)}' for p in ('lines4p', 'lines64p', 'lines256p', 'call')))
