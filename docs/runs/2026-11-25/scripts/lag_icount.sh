#!/bin/bash
# g1/h1 (2026-11-25): retired-instruction counts of one salt-1 sweep, main (a03b66a) against lag (f228f5f), A B A B, each
# run pinned to one CPU by icount.ps1 (ICOUNT.md). The exes are the f2 profile's (%LOCALAPPDATA%\claude-runs\tatic\
# 2026-11-25-lag-prof\d_<arm>), copied into $RUN_DIR/exe_<arm> with an .exe.env of MACHINE_STATE=0, SALT=1, SWEEP_OUT and
# SWEEP_LANES=<lanes>. A sweep is a parent plus one worker process per lane (loop i on lane i % lanes), so with 3 lanes each
# loop has its own process. Usage: lag_icount.sh [cpu (4)] [lanes (2)] [rounds (2)]; per run $RUN_DIR/<i>_<arm>.txt and
# the loops' cold_streams.tsv in $RUN_DIR/out_<i>.
cpu=${1:-4}; lanes=${2:-2}; rounds=${3:-2}
prof="$LOCALAPPDATA/claude-runs/tatic/2026-11-25-lag-prof"
arms=(); for _ in $(seq "$rounds"); do arms+=(main lag); done
i=0
for arm in "${arms[@]}"; do
  i=$((i + 1)); out="$RUN_DIR/${i}_$arm.txt"; e="$RUN_DIR/exe_$arm"
  mkdir -p "$e" && cp -n "$prof/d_$arm/church-bv.exe" "$e/" || exit 1
  printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$RUN_DIR/out_$i")" "SWEEP_LANES=$lanes" > "$e/church-bv.exe.env"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$e/church-bv.exe")" -Runs 1 -Cpu $cpu -ExeArgs sweep -Out "$(cygpath -w "$RUN_DIR/icount_$i")" < /dev/null > "$out" 2>&1
  sum=$(awk -F'\t' '$1 ~ /^[0-9]+$/ { s += $3; n++ } END { printf "%d procs %.0f", n, s }' "$out")
  echo "run $i $arm: $sum" | tee -a "$RUN_DIR/summary.txt"
done
awk '{ a[$3] = a[$3] " " $6 } END { for (k in a) print k ":" a[k] }' "$RUN_DIR/summary.txt" | tee "$RUN_DIR/headline.txt"
