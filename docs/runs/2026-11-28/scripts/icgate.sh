#!/bin/bash
# p2 (2026-11-28): icount of the l3 gate's own loop-1 W50 mines (salts 4-6, mines 0 and 1, arms A = cap 100, B = cap 50) on
# 6 CPUs, to set the gate's job-CPU drop (19%) beside m3's 37% on one mine. One exe for both arms: m3's N (main 21623f5,
# icmine.patch), A with RULEMINER_SCORE_VISIT=100. Each mine's env is j1's (icmine.sh) with the gate's own law file and,
# for mine 1, base = the arm's rules.txt after mine 0 (loop 1 starts from no rules).
# y4 (2026-11-29): LOOP=<n> (default 1) takes loop n's mines instead, with the same bases (each loop starts from no rules);
# check then runs s4's mines 0 and 1.
# Usage under run.ps1: icgate.sh check (run s4's mine 1 of both arms once unpinned: rules must equal the saved ones) | count | env <salt> <arm> <mine> (write that mine's settings file, print its dir; y3)
set -o pipefail
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-l3-scgate/W50"; I="$LOCALAPPDATA/claude-runs/tatic/j1-icmine"; G="$I/gate"
EXE="$I/N.exe"
setup() { # setup <salt> <arm> <mine>: writes $G/<salt><arm><mine>/env.txt, prints the dir
  local s=$1 a=$2 k=$3 d="$L/s$1_$2/cold_streams_streams_${LOOP:-1}_none" o="$G/s$1$2$3${LOOP:+_l$LOOP}"; mkdir -p "$o"
  cp -f "$d/laws_mine_$k.txt" "$o/laws.txt" || return 1
  if [ "$k" = 0 ]; then : > "$o/base.txt"; else head -n "$(grep -c '^RULEMINER chosen' "$d/mine_0.log")" "$d/rules.txt" > "$o/base.txt"; fi
  grep '^RULEMINER chosen' "$d/mine_$k.log" > "$o/chosen_saved.txt"
  { printf '%s\n' LT_ON_TOP=1 RULEMINER_FAST=1 RULEMINER_SHUFFLE=1 RULEMINER_PHASE=1 MACHINE_BANNER=0 RULEMINER_THREADS=6 JOIN_VISIT=100 \
      "RULEMINER_BASE=$(cygpath -w "$o/base.txt")" "RULEMINER_LAWFILE=$(cygpath -w "$o/laws.txt")"
    [ "$a" = A ] && echo RULEMINER_SCORE_VISIT=100; } > "$o/env.txt"
  echo "$o"
}
if [ "$1" = check ]; then
  for k in ${LOOP:+0} 1; do for a in A B; do o=$(setup 4 $a $k) || exit 1
    s=$(date +%s.%N); "$EXE" mine "$(cygpath -w "$o/env.txt")" > "$RUN_DIR/mine_s4$a$k.log" 2>&1 || exit 1; e=$(date +%s.%N)
    grep '^RULEMINER chosen' "$RUN_DIR/mine_s4$a$k.log" | cmp -s - "$o/chosen_saved.txt" && r="rules same" || r="rules DIFFER"
    echo "s4$a$k: $r; wall $(awk "BEGIN{print $e - $s}") s" | tee -a "$RUN_DIR/summary.txt"
  done; done
fi
if [ "$1" = count ]; then
  for s in 4 5 6; do for k in 0 1; do for a in A B; do o=$(setup $s $a $k) || exit 1
    powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -d "$EXE")" -Runs 1 -Cpu 0,1,2,3,4,5 \
      -ExeArgs "mine,$(cygpath -d "$o/env.txt")" > "$RUN_DIR/ic_s$s$a$k.txt" 2>&1 || exit 1
    echo "s$s$a$k $(awk -F'\t' '$1 ~ /^[0-9]+$/ {print $3}' "$RUN_DIR/ic_s$s$a$k.txt")" | tee -a "$RUN_DIR/summary.txt"
  done; done; done
  awk '{n=substr($1,3,1); t[n]+=$2} END {printf "A %.1f G  B %.1f G  B/A %.4f\n", t["A"]/1e9, t["B"]/1e9, t["B"]/t["A"]}' "$RUN_DIR/summary.txt" | tee -a "$RUN_DIR/summary.txt"
fi
if [ "$1" = env ]; then setup "$2" "$3" "$4" || exit 1; exit 0; fi
echo "$(tr '\n' ' ' < "$RUN_DIR/summary.txt")" > "$RUN_DIR/headline.txt"
