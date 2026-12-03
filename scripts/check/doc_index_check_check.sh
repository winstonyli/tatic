#!/usr/bin/env bash
# doc_index_check_check.sh: doc_index_check.sh fails on a file left out of the index, a dead link, a file over the limit and a line count in an entry (fixture docs in a temp dir).
. "$(dirname "$0")/lib.sh"; tmp; guard=(bash "$here/doc_index_check.sh" "$t")
for d in tier-cycle related-work; do
  mkdir -p "$t/docs/$d"; printf 'x\n' > "$t/docs/$d/a.md"; printf '[a](a.md)\n' > "$t/docs/$d/README.md"
done
want "an index that agrees passes" 0 ''
printf 'x\n' > "$t/docs/tier-cycle/b.md"
want "a file left out of the index fails" 1 'not in the index: b.md'
rm "$t/docs/tier-cycle/b.md"; printf '[c](c.md)\n' >> "$t/docs/related-work/README.md"
want "a dead link fails" 1 'dead link in the index: c.md'
printf '[a](a.md)\n' > "$t/docs/related-work/README.md"; seq 2000 > "$t/docs/tier-cycle/a.md"
want "a file at the limit passes" 0 ''
seq 2001 > "$t/docs/tier-cycle/a.md"
want "a file over the limit fails" 1 'over 2000 lines: a.md'
printf 'x\n' > "$t/docs/tier-cycle/a.md"; printf -- '- [a.md](a.md): A, 1 lines\n' > "$t/docs/tier-cycle/README.md"
want "an entry with a line count fails" 1 'line count in the index: a.md'
printf -- '- [a.md](a.md): A\n' > "$t/docs/tier-cycle/README.md"
want "an entry without one passes" 0 ''
finish
