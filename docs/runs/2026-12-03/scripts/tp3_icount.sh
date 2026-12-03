#!/bin/bash
# tp3_icount.sh (tpland, 2026-12-03): retired instructions of one scoring-heavy loop (`loop-stream`, mode loop, phase 1, salt 1,
# B=100 K=3, 6 mining threads, CHECK_FAST, the extras the driver draws itself: a sweep's cold loop 1 at salt 1) for the exes
# b1 (the lazy stream filter), b2 (+ the search arena) and b3 (+ the examined set computed from the expanded terms),
# interleaved b1 b2 b3 for ROUNDS rounds of 3 runs each on CPUs 0-5. The settings are each exe's .env (LOOP_OUT = the shared
# out dir); after each call the loop's rules.txt is compared with the first b1 run's (tpland-exe/rules_ref.txt).
# Each exe's `<exe>.env` was made by hand: LOOP_MODE=loop, LOOP_OUT=<out dir, short path>, SPHASE=1, RULEMINER_FAST=1,
# RULEMINER_SHUFFLE=1, CHECK_FAST=1, MACHINE_STATE=0, THREADS=6, B=100, K=3, MIMALLOC_ALLOW_LARGE_OS_PAGES=0 (move them away
# before a gate: a sweep reads them too). A run's count is its two processes' sum: the loop and its worker (icount lists both).
# Usage under run.ps1: tp3_icount.sh [ROUNDS=2 [ARMS="b1 b2 b3" [FIRST_ROUND=1]]]
set -o pipefail
X="$LOCALAPPDATA/tpland-exe"; ic="$HOME/.claude/samply/icount.ps1"; out="$LOCALAPPDATA/icount-tpland/out"
for r in $(seq "${3:-1}" "$((${3:-1} + ${1:-2} - 1))"); do for x in ${2:-b1 b2 b3}; do
  powershell -NoProfile -File "$(cygpath -w "$ic")" -Exe "$(cygpath -d "$X/$x.exe")" -Runs 3 -Cpu 0,1,2,3,4,5 -ExeArgs loop-stream > "$RUN_DIR/ic_${r}_$x.txt" 2>&1 || exit 1
  [ -f "$X/rules_ref.txt" ] || cp "$out/rules.txt" "$X/rules_ref.txt"
  cmp -s "$out/rules.txt" "$X/rules_ref.txt" && s="rules same" || s="rules DIFFER"
  echo "round $r $x: $s; $(awk -F'\t' '$1 ~ /^[0-9]+$/ {printf "%s ", $3}' "$RUN_DIR/ic_${r}_$x.txt")" | tee -a "$RUN_DIR/summary.txt"
done; done
tr '\n' ' ' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
