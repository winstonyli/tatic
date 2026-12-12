# l_positions.py ERRLOG OUTLOG [ROW..]: per row of the l3 probe (run 2026-12-12-l3-stages3; patch ../patches/l-probe.patch), the gate
# build's work by stage (statement, prove) and, for the rows named, by position: open+close[callees]c<code length>.
import io, re, sys
err = [l.strip() for l in io.open(sys.argv[1], encoding='utf-8', errors='replace') if re.match(r'(POS|STAGES|PROVE) ', l)]
rows = [re.search(r'(\w+)\t(?:pipe|direct)\t.*?\tbuild (\d+)', l) for l in io.open(sys.argv[2], encoding='utf-8')]
rows = [(m[1], int(m[2])) for m in rows if m]
blocks, cur = [], None
for l in err:
    if l.startswith('STAGES'):
        cur = {'st': [int(x) for x in re.findall(r'\d+', l)], 'pos': []}
    elif l.startswith('POS'):
        m = re.match(r'POS (\d+) open (\d+) close (\d+) callees \[(.*?)\] code (\d+)', l)
        cur['pos'].append((int(m[1]), int(m[2]), int(m[3]), m[4], int(m[5])))
    else:
        cur['prove'] = int(l.split()[1]); blocks.append(cur)
assert len(blocks) == len(rows), (len(blocks), len(rows))
for (n, bld), b in zip(rows, blocks):
    op, cl = sum(p[1] for p in b['pos']), sum(p[2] for p in b['pos'])
    print(f"{n:22} build {bld:7} source_fn {b['st'][0]:6} checks {b['st'][1]:5} statement {b['st'][2]:6} prove {b['prove']:7} = open {op:7} + close {cl:6} | closed calls {len(b['pos'])} distinct {len(set(p[0] for p in b['pos']))}")
names = [r[0] for r in rows]
for want in sys.argv[3:]:
    b = blocks[names.index(want)]
    print(want, ' '.join(f"p{p[0]}:{p[1]}+{p[2]}[{p[3]}]c{p[4]}" for p in b['pos']))
