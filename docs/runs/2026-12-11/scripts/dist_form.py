# dist_form.py DIR [DIR_OLD]: over a pipeline census replay with the form and tree columns (replay.tsv of the run folder),
# the count of each (verdict, form), the terms that install their source though the specialiser changed them and how
# many of those are over the tree cap, and the largest specialised tree; with DIR_OLD, whether verdict, work and
# bytes equal that run's row by row.
import io, sys, collections
rows = [l.rstrip('\n').split('\t') for l in io.open(sys.argv[1] + '/replay.tsv', encoding='utf-8') if l.strip()]
c = collections.Counter((r[1], r[5]) for r in rows)
print(len(rows), dict(c))
src = [r for r in rows if r[5] == 'source' and int(r[6]) > 0]
print('source installed though the specialiser changed the term:', len(src), 'of them over the tree cap 16384:', sum(int(r[6]) > 16384 for r in src))
print('largest specialised tree, installed specialised:', max(int(r[6]) for r in rows if r[5] == 'specialised'), 'any:', max(int(r[6]) for r in rows))
old = [] if len(sys.argv) < 3 else [l.rstrip('\n').split('\t') for l in io.open(sys.argv[2] + '/replay.tsv', encoding='utf-8') if l.strip()]
if old: print("verdict, work and bytes equal the other run row by row:", all(a[:2] == b[:2] and a[3:5] == b[3:5] for a, b in zip(rows, old)) and len(rows) == len(old))
