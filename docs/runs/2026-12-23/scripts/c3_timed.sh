#!/bin/bash
# c3 timed alternation: run c3_old.exe and c3_new.exe A B A B ... N times each (d=2e7, K applies in-process); raw per-apply ns to $RUN_DIR/times.txt (arm rep n ns). Args: [N=10] [d=20000000] [K=5]
B="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/c3/r"
N=${1:-10}; D=${2:-20000000}; K=${3:-5}
OUT="${RUN_DIR:?}/times.txt"
: > "$OUT"
for rep in $(seq 1 "$N"); do
  for arm in old new; do
    "$B/c3_$arm.exe" "$D" "$K" 2> "$RUN_DIR/raw_${arm}_$rep.txt" || { echo "fail $arm $rep" >&2; exit 1; }
    sed -n "s/^apply d=[0-9]* n=\([0-9]*\) ns=\([0-9]*\)/$arm $rep \1 \2/p" "$RUN_DIR/raw_${arm}_$rep.txt" >> "$OUT"
  done
done
echo "c3 timed: $(wc -l < "$OUT") applies, N=$N d=$D K=$K" > "$RUN_DIR/headline.txt"
