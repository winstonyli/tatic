#!/bin/bash
# c1 (2026-11-26): does lt as a word own part of the floor? Main (acd20bd, A) against main plus lt-word's miner half
# (branch ltminer, B), each at EXTRAS_N 319 (E0) and 5828 (E1, the old 79200 arm), salts 1-3, counts only; then cell P,
# B's checker on A at E1's rules (held only). Exes in %LOCALAPPDATA%\claude-runs\tatic\ltm-exes (ltbuild in the run row).
# Usage: run from the ltminer worktree root under run.ps1 (needs RUN_DIR): ltfloor.sh <salts...>
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"
cp -f "$X/A.exe" "$X/A1.exe" && cp -f "$X/B.exe" "$X/B1.exe" || exit 1
printf 'EXTRAS_N=5828\n' > "$X/A1.exe.env"; printf 'EXTRAS_N=5828\n' > "$X/B1.exe.env"
base="$RUN_DIR"; rc=0
mkdir -p "$base/e1" "$base/p1"
# E0_FROM=<run dir>: take e0 from an earlier run of this script (2026-11-26-ltfloor finished e0 before the machine crashed)
if [ -n "${E0_FROM:-}" ]; then
  cp -r "$(cygpath -u "$E0_FROM")/e0" "$base/e0" && tr -d '\0' < "$(cygpath -u "$E0_FROM")/e0.log" > "$base/e0.log" || exit 1
else
  mkdir -p "$base/e0"
  RUN_DIR="$base/e0" JOBS=3 ARM_MB=12288 bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A.exe")" "$(cygpath -d "$X/B.exe")" "$@" > "$base/e0.log" 2>&1 || rc=1
fi
RUN_DIR="$base/e1" JOBS=1 ARM_MB=20480 bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A1.exe")" "$(cygpath -d "$X/B1.exe")" "$@" > "$base/e1.log" 2>&1 || rc=1
RUN_DIR="$base/p1" bash scripts/gate/streams_ab.sh --held-only "$(cygpath -d "$X/B1.exe")" "$(cygpath -w "$base/e1")" A "$@" > "$base/p1.log" 2>&1 || rc=1
for e in e0 e1; do echo "$e: $(grep -h '^salt .*: M' "$base/$e.log" | tr '\n' ' ') lt A $(cat "$base/$e"/s*_A/held_lt_total.txt | awk '{s+=$1} END {print s}') B $(cat "$base/$e"/s*_B/held_lt_total.txt | awk '{s+=$1} END {print s}')"; done > "$base/summary.txt"
grep -h '^salt' "$base/p1.log" >> "$base/summary.txt"
echo "e0 $(tail -1 "$base/e0.log"); e1 $(tail -1 "$base/e1.log")" > "$base/headline.txt"
exit $rc
