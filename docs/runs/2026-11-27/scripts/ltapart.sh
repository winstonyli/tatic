#!/bin/bash
# n1 (2026-11-27): does the miner's candidate cap (the first 400 applicable candidates, smallest left side first) let the
# `lt` candidates take the lt-free ones' places in j1's C1? A (c1's main exe, cached from j1's run) against C2: ltminer with
# `RULEMINER_LT_APART=1` (the cap applied to the `lt`-naming candidates and the others apart), `LT_ON_TOP=1`, EXTRAS_N 5828,
# salts as given. The mine logs print how many of the first 400 named `lt`. Usage: from the ltminer worktree root under run.ps1: ltapart.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"
CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ltminer" cargo build --release -p church-bv -j 8 > "$RUN_DIR/build.log" 2>&1 || exit 1
cp -f "$LOCALAPPDATA/cargo-targets/tatic-ltminer/release/church-bv.exe" "$X/C2.exe" || exit 1
printf 'EXTRAS_N=5828\nLT_ON_TOP=1\nRULEMINER_LT_APART=1\n' > "$X/C2.exe.env"
md5sum "$X"/A1.exe "$X"/C2.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; mkdir -p "$base/C2"; rc=0
RUN_DIR="$base/C2" JOBS=1 ARM_MB=20480 ARM_CACHE="$(cygpath -w "$J/cache")" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A1.exe")" "$(cygpath -d "$X/C2.exe")" "$@" > "$base/C2.log" 2>&1 || rc=1
{ echo "C2: $(grep -h '^salt .*: M' "$base/C2.log" | tr '\n' ' ') lt B $(cat "$base/C2"/s*_B/held_lt_total.txt | awk '{s+=$1} END {print s}')"; grep -h '^total' "$base/C2.log"
  grep -rh 'applicable candidates' "$base/C2"/s*_B --include='mine_*.log'; grep -rh 'ENV RULEMINER_LT_APART' "$base/C2" | sort | uniq -c
  for f in "$base/C2"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; } > "$base/summary.txt"
echo "C2 $(tail -1 "$base/C2.log")" > "$base/headline.txt"
exit $rc
