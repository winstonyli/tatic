#!/bin/bash
# l2 and l4 (2026-11-25): retired-instruction counts of one salt-1 sweep per run, pinned to CPU 4 by icount.ps1 (ICOUNT.md),
# of the exes l2_l4_build.sh made (run 2026-11-25-l2-l4-build). l2: l2a l2b l2a l2b at 2 lanes. l4: l4main l4lag at 3 lanes,
# each loop's worker pid read from the worker_pid.txt the patch writes beside its logs, so $RUN_DIR/<i>_<name>.loops maps
# loop -> pid -> instructions. Usage: l2_l4_icount.sh [cpu (4)]
cpu=${1:-4}; b="$LOCALAPPDATA/claude-runs/tatic/2026-11-25-l2-l4-build"
i=0
for run in l2a:2 l2b:2 l2a:2 l2b:2 l4main:3 l4lag:3; do
  name=${run%:*}; lanes=${run#*:}; i=$((i + 1)); out="$RUN_DIR/${i}_$name.txt"; e="$RUN_DIR/exe_$name"
  mkdir -p "$e" && cp -n "$b/exe_$name/church-bv.exe" "$e/" || exit 1
  printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$RUN_DIR/out_$i")" "SWEEP_LANES=$lanes" > "$e/church-bv.exe.env"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$e/church-bv.exe")" -Runs 1 -Cpu $cpu -ExeArgs sweep -Out "$(cygpath -w "$RUN_DIR/icount_$i")" < /dev/null > "$out" 2>&1
  sum=$(awk -F'\t' '$1 ~ /^[0-9]+$/ { s += $3; n++ } END { printf "%d procs %.0f", n, s }' "$out")
  echo "run $i $name: $sum" | tee -a "$RUN_DIR/summary.txt"
  if [ "$lanes" = 3 ]; then
    for l in 1 2 3; do
      p=$(cut -f1 "$RUN_DIR/out_$i/cold_streams_streams_${l}_none/worker_pid.txt" | sort -u | tr '\n' ' ')
      for q in $p; do awk -F'\t' -v q="$q" -v l="$l" '$2 == q { printf "loop %s pid %s %.1f G\n", l, q, $3 / 1e9 }' "$out"; done
    done | tee "$RUN_DIR/${i}_$name.loops"
  fi
done
awk '{ a[$3] = a[$3] " " $6 } END { for (k in a) print k a[k] }' "$RUN_DIR/summary.txt" | tee "$RUN_DIR/headline.txt"
