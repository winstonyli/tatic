"""j (Decide j probes): turns the replayed corpora into `name<TAB>source` files for j_ed.py's tests. Usage: python -P j_prep.py <tree> <scratch>/b2/templates_h.tsv <outdir>
Writes census_fr.tsv (docs/runs/2026-12-11/census-fr.tsv: name = its 6th column), templates_all.tsv (4391 h2 and m1 templates), templates_b2.tsv (the 86 rows of docs/runs/2026-12-21/b2_templates.tsv)."""
import sys, io
T, TPL, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
def w(name, rows):
    with io.open(OUT + '/' + name, 'w', encoding='utf-8', newline='\n') as h:
        for n, s in rows: h.write(n + '\t' + s + '\n')
cf = [l.rstrip('\r\n').split('\t') for l in io.open(T + '/docs/runs/2026-12-11/census-fr.tsv', encoding='utf-8', newline='') if l.strip()]
assert all(len(r) == 7 for r in cf)
w('census_fr.tsv', [(r[0][:8] + ':' + r[5], r[6]) for r in cf])
tp = [l.rstrip('\r\n').split('\t') for l in io.open(TPL, encoding='utf-8', newline='') if l.strip()]
assert all(len(r) == 3 for r in tp)
w('templates_all.tsv', [(r[1], r[2]) for r in tp])
src = {r[1]: r[2] for r in tp}
b2 = [l.rstrip('\r\n').split('\t') for l in io.open(T + '/docs/runs/2026-12-21/b2_templates.tsv', encoding='utf-8', newline='')][1:]
assert len(b2) == 86
for r in b2: assert src[r[0]] == r[-1], r[0]
w('templates_b2.tsv', [(r[0], r[-1]) for r in b2])
print(len(cf), len(tp), len(b2))
