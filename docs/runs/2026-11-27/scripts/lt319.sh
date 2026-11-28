#!/bin/bash
# u1 (2026-11-27): `lt` on top at main's default extras (319). o1's C4 exe (ltminer ac05c62, a cap per group of words on top)
# with LT_ON_TOP=1 and no EXTRAS_N, at caps 400 (CD) and 800 (CD8), against main's AD and AD8 (main 29be459, cached from s1).
# Counts only, JOBS=2. Usage: from the ltminer worktree root under run.ps1: lt319.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"
cp -f "$X/C4.exe" "$X/CD.exe" && printf 'LT_ON_TOP=1\n' > "$X/CD.exe.env" || exit 1
cp -f "$X/C4.exe" "$X/CD8.exe" && printf 'LT_ON_TOP=1\nRULEMINER_CANDIDATES=800\n' > "$X/CD8.exe.env" || exit 1
md5sum "$X"/AD.exe "$X"/C4.exe "$X"/CD.exe "$X"/CD8.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate AD CD "$@"; gate AD8 CD8 "$@"
for c in CD CD8; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}')"; grep -h '^total' "$base/$c.log"
  grep -rh 'applicable candidates' "$base/$c"/s*_[AB] --include='mine_*.log' | sort | uniq -c | sort -rn | head -6
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "CD $(tail -1 "$base/CD.log"); CD8 $(tail -1 "$base/CD8.log")" > "$base/headline.txt"
exit $rc
