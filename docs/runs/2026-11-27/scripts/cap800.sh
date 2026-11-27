#!/bin/bash
# p1 (2026-11-27): is n1's recovery from capping the `lt` candidates apart, or only from scoring more of them? A (cached
# from j1) against C3: n1's C2 exe (ltminer f5cfa6f) with one joint cap of 800 (`RULEMINER_CANDIDATES=800`, no
# `RULEMINER_LT_APART`), `LT_ON_TOP=1`, EXTRAS_N 5828. Usage: from the ltminer worktree root under run.ps1: cap800.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"
cp -f "$X/C2.exe" "$X/C3.exe" || exit 1
printf 'EXTRAS_N=5828\nLT_ON_TOP=1\nRULEMINER_CANDIDATES=800\n' > "$X/C3.exe.env"
md5sum "$X"/A1.exe "$X"/C3.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; mkdir -p "$base/C3"; rc=0
RUN_DIR="$base/C3" JOBS=1 ARM_MB=20480 ARM_CACHE="$(cygpath -w "$J/cache")" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A1.exe")" "$(cygpath -d "$X/C3.exe")" "$@" > "$base/C3.log" 2>&1 || rc=1
{ echo "C3: $(grep -h '^salt .*: M' "$base/C3.log" | tr '\n' ' ') lt B $(cat "$base/C3"/s*_B/held_lt_total.txt | awk '{s+=$1} END {print s}')"; grep -h '^total' "$base/C3.log"
  grep -rh 'applicable candidates' "$base/C3"/s*_B --include='mine_*.log'; grep -rh 'ENV RULEMINER_CANDIDATES' "$base/C3" | sort | uniq -c
  for f in "$base/C3"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; } > "$base/summary.txt"
echo "C3 $(tail -1 "$base/C3.log")" > "$base/headline.txt"
exit $rc
