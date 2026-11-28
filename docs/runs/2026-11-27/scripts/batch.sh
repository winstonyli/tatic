#!/bin/bash
# z1 (2026-11-27): RULEMINER_BATCH, a round's winner plus the gaining candidates on laws none taken touches. Z0 (no env)
# against X0 (x1's exe, cached): the switch off changes nothing (rules same in 9 of 9 expected). ZB (RULEMINER_BATCH=1)
# against X0: what batching costs a plain run. ZW (LT_ON_TOP=1, LT_EXTRAS_N=728, RULEMINER_BATCH=1) against MW1 (w1's arm,
# cached): whether batching cuts w1's 26x. Counts only, JOBS=2. Usage: from the main checkout under run.ps1: batch.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"; T="$LOCALAPPDATA/cargo-targets/tatic-ltmain"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
cargo build --release -p church-bv -j 8 --target-dir "$T" > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in Z0 ZB ZW; do cp -f "$T/release/church-bv.exe" "$X/$a.exe" || exit 1; done
: > "$X/Z0.exe.env"; printf 'RULEMINER_BATCH=1\n' > "$X/ZB.exe.env"; printf 'LT_ON_TOP=1\nLT_EXTRAS_N=728\nRULEMINER_BATCH=1\n' > "$X/ZW.exe.env"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate X0 Z0 "$@"; gate X0 ZB "$@"; gate MW1 ZW "$@"
for c in Z0 ZB ZW; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}')"; grep -h '^total\|^streams_ab' "$base/$c.log"
  for s in A B; do echo " $s rounds $(cat "$base/$c"/s*_$s/cold*/mine_*.log | grep -c 'time round over') batch $(cat "$base/$c"/s*_$s/cold*/mine_*.log | grep -c '^RULEMINER chosen (batch)') mine match $(cat "$base/$c"/s*_$s/cold*/mine_*.log | grep -h '^WORK' | awk -F'[ =]' '{m+=$5} END {print m}')"; done
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "$(for c in Z0 ZB ZW; do printf '%s %s; ' $c "$(tail -1 "$base/$c.log")"; done)" > "$base/headline.txt"
exit $rc
