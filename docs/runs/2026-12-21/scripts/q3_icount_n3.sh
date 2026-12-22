#!/bin/bash
# q3: icount per arm and term at the third call level (N3), as q3_icount_all.sh does at N1 and N2.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q3/os"
OUT="$S/icount_n3.tsv"
: > "$OUT"
for cell in "factorial 1001000" "gcd 1001000" "sum 501000" "fib 101000" "gcd 201000"; do
 set -- $cell
 for arm in A B; do
  r=$(powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$S/q3_$arm.exe" -Runs 6 -Cpu 4 -ExeArgs $1,run,1,$2 2>&1 | grep -E '^[0-9]+\s|^n 6' | tr '\n' ' ')
  echo -e "$arm\t$1\t$2\t$r" | tee -a "$OUT"
 done
done
echo "headline: icount_n3 done" > "$RUN_DIR/headline.txt"
