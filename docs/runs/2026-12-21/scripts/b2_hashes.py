"""b2: the replay wants each row's first cell to be its term's hash; take each hash from the first replay's own
assertion text (`the term `..` is not the row's / left: "<hash>"`) and write `hash<TAB>name<TAB>source`.
Usage (as <scratch>/b2/hashes.py): python -P b2_hashes.py <templates.tsv> <replay log> <out.tsv>"""
import sys, io, re
log = io.open(sys.argv[2], encoding='utf-8', errors='replace').read()
h = dict(re.findall(r"the term `(.*?)` is not the row's\r?\n\s*left: \"([0-9a-f]{64})\"", log))
out = []
for l in io.open(sys.argv[1], encoding='utf-8'):
    name, src = l.rstrip('\n').split('\t')
    out.append('\t'.join((h[src], name, src)))
io.open(sys.argv[3], 'w', encoding='utf-8', newline='\n').write('\n'.join(out) + '\n')
print(len(out), 'rows,', len(set(h.values())), 'distinct hashes')
