# census_dedup.py IN OUT: the census input of the distribute step's acceptance (spec
# docs/superpowers/specs/2026-12-11-distribute-step-design.md, "Acceptance"): the rows of IN (a census tests.tsv,
# the term's hash in the first cell, its printed text in the last), first row of each distinct hash, in file order.
# Prints the row count.
import io, sys
seen, out = set(), []
for line in io.open(sys.argv[1], encoding='utf-8', newline=''):
    key = line.split('\t', 1)[0]
    if line.strip() and key not in seen:
        seen.add(key)
        out.append(line)
io.open(sys.argv[2], 'w', encoding='utf-8', newline='').writelines(out)
print(len(out))
