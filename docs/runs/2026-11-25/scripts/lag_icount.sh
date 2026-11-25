#!/bin/bash
# g1 (2026-11-25): retired-instruction counts of one salt-1 sweep, main (a03b66a) against lag (f228f5f), A B A B, each run
# pinned to one CPU by icount.ps1 (ICOUNT.md); the exes and their .exe.env (MACHINE_STATE=0, SALT=1, SWEEP_OUT) are the f2
# profile's, in %LOCALAPPDATA%\claude-runs\tatic\2026-11-25-lag-prof\d_<arm>. A sweep is 3 processes of one image, so a
# run's count is the sum over its pids. Usage: lag_icount.sh [cpu] (default 4); output in $RUN_DIR/<i>_<arm>.txt.
cpu=${1:-4}
prof="$LOCALAPPDATA/claude-runs/tatic/2026-11-25-lag-prof"
i=0
for arm in main lag main lag; do
  i=$((i + 1)); out="$RUN_DIR/${i}_$arm.txt"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$prof/d_$arm/church-bv.exe")" -Runs 1 -Cpu $cpu -ExeArgs sweep -Out "$(cygpath -w "$RUN_DIR/icount_$i")" < /dev/null > "$out" 2>&1
  sum=$(awk -F'\t' '$1 ~ /^[0-9]+$/ { s += $3; n++ } END { printf "%d procs %.0f", n, s }' "$out")
  echo "run $i $arm: $sum" | tee -a "$RUN_DIR/summary.txt"
done
awk '{ a[$3] = a[$3] " " $6 } END { for (k in a) print k ":" a[k] }' "$RUN_DIR/summary.txt" | tee "$RUN_DIR/headline.txt"
