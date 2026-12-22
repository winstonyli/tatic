"""Tabulate out_grid*.txt: one row per (term, d, which): result, pages, hp, secs. Usage: python -P q5_grid_tab.py <file> ..."""
import sys, re
rows = []
cur = None
for p in sys.argv[1:]:
    for l in open(p, encoding='utf-8', errors='replace'):
        l = l.rstrip('\n')
        m = re.match(r'RUN term=(\d+) d=(\d+) which=(\w+) rc=(\d+) secs=(\d+)', l)
        if m: cur = dict(t=int(m[1]), d=int(m[2]), w=m[3], rc=int(m[4]), secs=int(m[5]), res='(none)', extra=''); rows.append(cur); continue
        if l.startswith('Q5R\t') and cur:
            f = l.split('\t')
            if f[1] == 'warm': continue
            cur['res'] = f[4]; cur['extra'] = ' '.join(f[5:])
print('term\td\twhich\trc\tsecs\tresult\textra')
for r in sorted(rows, key=lambda r: (r['t'], r['d'], r['w'])): print('\t'.join(map(str, [r['t'], r['d'], r['w'], r['rc'], r['secs'], r['res'], r['extra']])))
