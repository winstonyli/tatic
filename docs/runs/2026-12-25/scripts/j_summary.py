"""Summary of the stream-size test (zz_j_sizes; session item o3, 2026-12-25): per neighbour size, the medians of the three rounds after 1 ms and 5 ms beside it and in the no-neighbour arm just before it.
Arg: j.txt (the run's "J round" lines)."""
import sys, re, collections
rows, prev = collections.defaultdict(list), None
for l in open(sys.argv[1]):
    m = re.match(r'J round (\d) neighbour (none|\d+ MiB): 0us (\d+) .*? 1000us (\d+) \(quiet (\S+), n (\d+)\); 5000us (\d+) ', l)
    if not m: continue
    v = (int(m[4]) / 1000, int(m[7]) / 1000, m[5], m[6])
    if m[2] == 'none': prev = v
    else:
        g = re.search(r'stream ([\d.]+) GB', l)
        rows[int(m[2].split()[0])].append((v, prev, float(g[1])))
print('size MiB | 1 ms beside it | 1 ms none before | above in | 5 ms beside it | 5 ms none before | above in | stream GB/s')
for k in sorted(rows):
    r = rows[k]
    f = lambda xs: ' '.join(f'{x:.1f}' for x in xs)
    print(f'{k:4d} | {f(a[0] for a, b, g in r)} | {f(b[0] for a, b, g in r)} | {sum(a[0] > b[0] for a, b, g in r)} of {len(r)} | {f(a[1] for a, b, g in r)} | {f(b[1] for a, b, g in r)} | {sum(a[1] > b[1] for a, b, g in r)} of {len(r)} | {f(g for a, b, g in r)}')
