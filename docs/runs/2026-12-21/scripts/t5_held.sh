#!/bin/bash
# t5 held: does a record written before a wrap and read after it give a wrong answer without a trap? q5_terms2.txt term 0:
# g = (lam (a) (add x a)) made once before the loop (a record at address 0), passed as a loop parameter and called every iteration, plus
# the 56 B/iter block of q5 term 0. Closed form (checked by the d=10 row): x = d, result = d*d + 3*d*(d+1)/2.
# Points: d = 10 (control), 50e6 (before the first wrap), 100e6 (after the first wrap, before the second).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/t5"
OUT="$S/out_held.txt"
: > "$OUT"
export Q5_FILE="$S/q5_terms2.txt"
for d in 10 50000000 100000000; do
  echo "RUN term=0 d=$d expect=$(( d*d + 3*d*(d+1)/2 ))" >> "$OUT"
  bash "$S/t5_run.sh" 0 $d >> "$OUT" 2>&1
done
echo "t5 held done" > "${RUN_DIR:?}/headline.txt"
