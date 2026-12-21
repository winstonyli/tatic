"""v3, v4: the variant arm's lines (v3_run.sh's arm_<shard>.txt) as one row a variant, and the outcome counts by variant.
A row: id, k, variant, outcome, the cause of the last wrapped attempt (as t4 counted it), the reported cause, the source.
Usage: python -P v3_tab.py <dir of arm_?.txt> <list.tsv> <out tsv>"""
import sys, io, re, glob, collections
TAB = chr(9)
d, lst, outp = sys.argv[1:4]
src = dict(l.rstrip('\n').split(TAB) for l in io.open(lst, encoding='utf-8'))
rows, cnt = [], collections.Counter()
for f in sorted(glob.glob(d + '/arm_?.txt')):
    for raw in io.open(f, encoding='utf-8', errors='replace'):
        raw = raw.rstrip('\r\n')
        if not (raw.startswith('SPIKE ') and TAB in raw): continue
        p = raw.split(TAB); ident, line = p[1], p[2]
        m = re.search(r' \{log=(.*)\}$', line)
        log = m.group(1).split('|') if m else []
        if m: line = line[:m.start()]
        out = 'Accepted' if line.startswith('Accepted') else 'NotCovered' if line.startswith('NotCovered') else 'declined' if line.startswith('declined') else line[:30]
        wraps = [re.search(r'declined-(.*)$', x).group(1) for x in log if x.startswith('wrap[') and 'declined-' in x]
        rep = [x.split(':', 1)[1] for x in log if x.startswith('reported:')]
        cause = (wraps[-1] if wraps else rep[-1] if rep else line.split(':', 1)[-1][:60]) if out != 'Accepted' else ''
        if out == 'NotCovered': cause = 'cycle' if 'cycle' in line else line[:60]
        k, var = ident.split(':')
        rows.append((int(k), var, ident, out, cause, rep[-1] if rep else '', src[ident]))
        cnt[(var, out, cause)] += 1
assert len(rows) == len(src), (len(rows), len(src))
rows.sort()
with io.open(outp, 'w', encoding='utf-8', newline='\n') as f:
    f.write(TAB.join(['id', 'k', 'variant', 'outcome', 'wrap_cause', 'reported', 'source']) + '\n')
    for k, var, ident, out, cause, rep, s in rows: f.write(TAB.join([ident, str(k), var, out, cause, rep, s]) + '\n')
print('variant\toutcome\tcause\tterms')
for key in sorted(cnt): print(TAB.join(key), cnt[key], sep=TAB)
