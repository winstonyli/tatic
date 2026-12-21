"""w3: the eta-expanded terms' outcomes beside the family's, one row a term, and the count of each before -> after pair.
Both inputs are the probe's `W3<TAB>k<TAB>outcome<TAB>source` lines. Usage: python -P w3_tab.py <family.txt> <list_out.txt> <out tsv>"""
import sys, io, collections
TAB = chr(9)
rd = lambda p: {r[1]: r for r in (l.rstrip('\r\n').split(TAB) for l in io.open(p, encoding='utf-8', errors='replace') if l.startswith('W3' + TAB))}
fam, new = rd(sys.argv[1]), rd(sys.argv[2])
c = collections.Counter()
with io.open(sys.argv[3], 'w', encoding='utf-8', newline='\n') as f:
    f.write(TAB.join(['k', 'before', 'after', 'source', 'eta_source']) + '\n')
    for k in sorted(new, key=int):
        c[(fam[k][2], new[k][2])] += 1
        f.write(TAB.join([k, fam[k][2], new[k][2], fam[k][3], new[k][3]]) + '\n')
print(len(new), 'terms')
for (a, b), n in sorted(c.items()): print(a, '->', b, n, sep=TAB)
