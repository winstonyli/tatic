"""d2, d3: from the probe's output, (1) each second attempt's first decline and own result, counted; (2) each family
term's pipeline answer against how many parameters past its written ones it is typed at (0: answers a number as
written; n: answers a function of n more; `any`: typed at every count from its least, a result never forced to a
number); writes the per-term table (k is the draw's index at seed 21; no source). Usage: python -P d23_tab.py <probe out.txt> <out.tsv>"""
import sys, io, re, collections
d2 = collections.Counter(); rows = []; c = collections.Counter(); pend = []
for l in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    l = l.rstrip('\r\n')
    if l.startswith('D2\t'):
        _, first, own = l.split('\t'); d2[(first, own)] += 1; pend.append(first + '>' + own)
    elif l.startswith('D3\t'):
        _, k, ans, typed, src = l.split('\t')
        typed = [int(x) for x in re.findall(r'\d+', typed)]
        m = re.match(r'\((?:lam|rec \S+) \(([^)]*)\)', src); written = len(m.group(1).split())
        extra = 'untyped' if not typed else ('any' if len(typed) > 1 else str(typed[0] - written))
        ans = re.sub(r'compiled at \d+', 'compiled', ans)
        c[(ans, extra)] += 1
        rows.append((k, ans, str(written), ' '.join(map(str, typed)), extra, ' | '.join(pend))); pend = []
for k, n in sorted(d2.items(), key=lambda x: -x[1]): print(*k, n, sep='\t')
print()
for k, n in sorted(c.items()): print(*k, n, sep='\t')
with io.open(sys.argv[2], 'w', encoding='utf-8', newline='\n') as f:
    f.write('k\tanswer\twritten\ttyped_at\textra\tsecond_attempts\n')
    for r in rows: f.write('\t'.join(r) + '\n')
