"""q5 tables. Usage: python -P q5_tab.py <out_k1.txt> <docs/runs/2026-12-21/k1_arms.tsv> <i3_applied.tsv> <out dir>
Checks arm E (and B) per term against k1_arms.tsv, writes q5_selfref.tsv, prints the tallies."""
import sys, collections
C = collections.Counter
outp, k1p, i3p, od = sys.argv[1:5]
rows = {}
for l in open(outp, encoding='utf-8', errors='replace'):
    if l.startswith('K1\t'):
        f = l.rstrip('\r\n').split('\t')
        rows[int(f[1])] = dict(k=int(f[1]), root=f[2], w=int(f[3]), n=int(f[4]), tc=int(f[5]), B=f[6], E=f[8], src=f[10], sr=f[11], nsr=int(f[12]), nf=int(f[13]))
ref = {}
hd = None
for i, l in enumerate(open(k1p, encoding='utf-8')):
    f = l.rstrip('\n').split('\t')
    if i == 0: hd = f; continue
    ref[int(f[0])] = dict(zip(hd, f))
i3 = {}
for i, l in enumerate(open(i3p, encoding='utf-8')):
    f = l.rstrip('\n').split('\t')
    if i == 0: ih = f; continue
    i3[int(f[0])] = dict(zip(ih, f))
print('rows', len(rows), 'ref', len(ref), 'same keys', rows.keys() == ref.keys() == i3.keys())
def short(a):
    if a == 'Accepted' or a.startswith('PANIC'): return a.split(' ')[0]
    if a.startswith('declined Outside('): return a[len('declined Outside('):].rstrip(')')
    if a.startswith('declined '): return a[len('declined '):]
    if a.startswith('NotCovered'): return 'NC:' + ' '.join(a[len('NotCovered: '):].split())[:70]
    return a[:40]
def norm(a):  # k1_arms.tsv has digits of positions replaced by N; compare after the same replacement
    import re
    return re.sub(r'\d+', 'N', a)
bad = 0
for k, r in rows.items():
    e, b = short(r['E']), short(r['B'])
    if norm(e) != norm(ref[k]['E']) or norm(b) != norm(ref[k]['B']): bad += 1
print('arm E / B mismatches against k1_arms.tsv:', bad)
tE = C(short(r['E']) for r in rows.values())
print('E tallies:', dict(tE.most_common(8)), 'Accepted', tE['Accepted'])
acc = [r for r in rows.values() if r['E'] == 'Accepted']
print('E Accepted', len(acc), '; selfref true', sum(1 for r in acc if r['sr'] == 'true'), '; false', sum(1 for r in acc if r['sr'] == 'false'), '; other', C(r['sr'] for r in acc if r['sr'] not in ('true', 'false')))
print('i3 wrapped_on Accepted', sum(1 for v in i3.values() if v['wrapped_on'] == 'Accepted'))
gained = [r for r in acc if i3[r['k']]['wrapped_on'] != 'Accepted']
lost = [k for k, v in i3.items() if v['wrapped_on'] == 'Accepted' and rows[k]['E'] != 'Accepted']
print('gained over wrapped_on', len(gained), '; lost', len(lost))
print('gained: selfref true', sum(1 for r in gained if r['sr'] == 'true'), 'false', sum(1 for r in gained if r['sr'] == 'false'))
print('gained by i3 wrapped_on cause:', dict(C(i3[r['k']]['wrapped_on'] for r in gained)))
print('gained selfref by cause:', dict(C((i3[r['k']]['wrapped_on'], r['sr']) for r in gained)))
print('not-gained (already Accepted in wrapped_on) with selfref true:', sum(1 for r in acc if i3[r['k']]['wrapped_on'] == 'Accepted' and r['sr'] == 'true'))
def dist(rs, name):
    g = collections.defaultdict(C)
    for r in rs: g[(r['root'], r['w'])][r['sr']] += 1
    print('\n==', name, ': by (root kind, written count) -> selfref counts')
    for key in sorted(g): print(key, dict(g[key]), 'total', sum(g[key].values()))
    g2 = collections.defaultdict(C)
    for r in rs: g2[r['root']][r['sr']] += 1
    print('by root kind:', {k: dict(v) for k, v in g2.items()})
dist(acc, 'E Accepted')
dist(gained, 'gained')
print('\nfuncs holding selfref per module (E Accepted, selfref true):', dict(sorted(C(r['nsr'] for r in acc if r['sr'] == 'true').items())))
print('module size (funcs) of selfref modules:', dict(sorted(C(r['nf'] for r in acc if r['sr'] == 'true').items())))
print('selfref-true Accepted by n (applied count):', dict(sorted(C(r['n'] for r in acc if r['sr'] == 'true').items())))
with open(od + '/q5_selfref.tsv', 'w', encoding='utf-8', newline='') as h:
    h.write('k\troot\twritten\tn\tE\tselfref\tnselfref\tnfuncs\ti3_wrapped_on\tgained\tsrc\n')
    for k in sorted(rows):
        r = rows[k]
        h.write('\t'.join(map(str, [k, r['root'], r['w'], r['n'], short(r['E']), r['sr'], r['nsr'], r['nf'], i3[k]['wrapped_on'], int(r in gained), r['src']])) + '\n')
print('wrote', od + '/q5_selfref.tsv')
