#!/usr/bin/env bash
# tour_check_check.sh: tour_check.sh passes a cite that resolves and fails on a missing path and a missing symbol (fixture tour in a temp dir).
. "$(dirname "$0")/lib.sh"; tmp; guard=(bash "$here/tour_check.sh" "$t")
mkdir -p "$t/docs" "$t/src/m"; printf 'fn real() {}\n' > "$t/src/m/a.rs"
printf '`src/m/a.rs#real` and `src/m#real`\n' > "$t/docs/TOUR.md"
want "a file cite and a directory cite that resolve pass" 0 '2 cites checked, 0 broken'
printf '`src/m/b.rs#real`\n' > "$t/docs/TOUR.md"
want "a missing path fails" 1 'missing path: src/m/b.rs#real'
printf '`src/m/a.rs#gone`\n' > "$t/docs/TOUR.md"
want "a missing symbol fails" 1 'missing symbol: src/m/a.rs#gone'
finish
