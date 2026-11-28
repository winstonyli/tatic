#!/bin/bash
# s1 r1 (2026-11-27): s1: A8 (main at a cap of 800, cached from q1) against C5: o1's C4 exe at a cap of 800 a group
# (`lt` on top), so lt-free candidates get A8's 800 slots. r1: main's candidate cap swept on A8's exe (main 29be459): A1
# (cached) against caps 1200 and 1600 at EXTRAS_N 5828, and at main's default extras (319) cap 400 against 800. Counts
# only, JOBS=2. Usage: from the ltminer worktree root under run.ps1: capsweep.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"
cp -f "$X/C4.exe" "$X/C5.exe" && printf 'EXTRAS_N=5828\nLT_ON_TOP=1\nRULEMINER_CANDIDATES=800\n' > "$X/C5.exe.env" || exit 1
for c in 1200 1600; do cp -f "$X/A8.exe" "$X/A$c.exe" && printf 'EXTRAS_N=5828\nRULEMINER_CANDIDATES=%s\n' $c > "$X/A$c.exe.env" || exit 1; done
cp -f "$X/A8.exe" "$X/AD.exe" && : > "$X/AD.exe.env" && cp -f "$X/A8.exe" "$X/AD8.exe" && printf 'RULEMINER_CANDIDATES=800\n' > "$X/AD8.exe.env" || exit 1
md5sum "$X"/A1.exe "$X"/A8.exe "$X"/C4.exe "$X"/C5.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate A8 C5 "$@"; gate A1 A1200 "$@"; gate A1 A1600 "$@"; gate AD AD8 "$@"
for c in C5 A1200 A1600 AD8; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}')"; grep -h '^total' "$base/$c.log"
  grep -rh 'applicable candidates' "$base/$c"/s*_[AB] --include='mine_*.log' | sort | uniq -c | sort -rn | head -6
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "$(for c in C5 A1200 A1600 AD8; do printf '%s %s; ' $c "$(tail -1 "$base/$c.log")"; done)" > "$base/headline.txt"
exit $rc
