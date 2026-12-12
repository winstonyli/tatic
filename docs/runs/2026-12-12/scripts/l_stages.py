# l_stages.py ERRLOG OUTLOG: per row of the l3 probe (runs 2026-12-12-l3-stages3; patch ../patches/l-probe.patch), the proof walk's
# counters summed over positions and the entry's own: law hypotheses, the walk, whnf, steps, continuation memo hits and misses.
import io, re, sys
rows = [re.search(r'(\w+)\t(?:pipe|direct)\t.*?\tbuild (\d+)', l) for l in io.open(sys.argv[2], encoding='utf-8')]
rows = [(m[1], int(m[2])) for m in rows if m]
blocks, cur, last = [], [], None
for l in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    if l.startswith('CNT '):
        v = [int(x) for x in re.findall(r'\d+', l)]
        last = v
    elif l.startswith('POS '):
        m = re.match(r'POS (\d+) open (\d+) close (\d+) callees \[(.*?)\]', l)
        cur.append((last, int(m[2]), len([x for x in m[4].split(',') if x.strip()])))
    elif l.startswith('PROVE '):
        blocks.append(cur); cur = []
assert len(blocks) == len(rows)
K = ['laws', 'sim', 'whnf', 'steps', 'hit', 'miss', 'slots', 'argeq']
for (n, bld), b in zip(rows, blocks):
    tot = [sum(p[0][i + 1] for p in b) for i in range(8)]
    op = sum(p[1] for p in b)
    e, eo, ec = b[-1]
    print(f"{n:21} open {op:7} | all: " + ' '.join(f"{k} {v}" for k, v in zip(K, tot)) + f" other {op - tot[0] - tot[1]}")
    print(f"{'':21} entry open {eo:7} callees {ec:2} | " + ' '.join(f"{k} {v}" for k, v in zip(K, e[1:])) + f" other {eo - e[1] - e[2]}")
