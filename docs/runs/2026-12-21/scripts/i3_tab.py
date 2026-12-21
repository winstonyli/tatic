"""i3: joins the two arms' rows (z1's second attempt on, off) into i3_applied.tsv and prints the cross tables.
Usage: python -P i3_tab.py <out_on.txt> <out_off.txt> <i3_applied.tsv>"""
import sys, collections
def rows(p):
    d = {}
    for l in open(p, encoding='utf-8', errors='replace'):
        if l.startswith('I3\t'):
            f = l.rstrip('\r\n').split('\t'); d[int(f[1])] = f[2:]
    return d
def short(a):
    return a.replace('declined Outside(', '').rstrip(')') if a.startswith('declined Outside(') else a.split(':')[0][:40]
on, off = rows(sys.argv[1]), rows(sys.argv[2])
assert on.keys() == off.keys()
C = collections.Counter
tabs = {k: C() for k in ('written on', 'written off', 'wrapped on', 'wrapped off')}
mv = C(); typedn = C(); dw = C()
with open(sys.argv[3], 'w', encoding='utf-8', newline='\n') as h:
    h.write('k\twritten\tcount\ttyped_counts\twritten_on\twrapped_on\twritten_off\twrapped_off\n')
    for k in sorted(on):
        w, n, tl, a, b = on[k]; w2, n2, tl2, c, d = off[k]
        assert (w, n, tl) == (w2, n2, tl2)
        a, b, c, d = map(short, (a, b, c, d))
        h.write('\t'.join([str(k), w, n, tl, a, b, c, d]) + '\n')
        for name, v in zip(tabs, (a, c, b, d)): tabs[name][v] += 1
        mv[(a, b, c, d)] += 1; typedn[tl] += 1; dw[int(n) - int(w)] += 1
print(len(on), 'terms; typed-count sizes', dict(typedn), '; count minus written', dict(sorted(dw.items())))
for name, t in tabs.items(): print(name, dict(sorted(t.items(), key=lambda x: -x[1])))
print('written_on, wrapped_on, written_off, wrapped_off:')
for k, v in sorted(mv.items(), key=lambda x: -x[1]): print(v, k)
