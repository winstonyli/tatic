#!/bin/bash
# icount per arm/term at N1 and N2 calls; per-call instructions = (c2-c1)/(1.1*(N2-N1))
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q3/os"
OUT="$S/icount.tsv"
: > "$OUT"
declare -A N2=([factorial]=201000 [fib]=21000 [gcd]=201000 [sum]=101000 [straight_line]=201000 [inc]=201000)
for t in factorial fib gcd sum straight_line inc; do
 for n in 1000 ${N2[$t]}; do
  for arm in A B; do
   r=$(powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$S/q3_$arm.exe" -Runs 6 -Cpu 4 -ExeArgs $t,run,1,$n 2>&1 | grep '^n 6')
   echo -e "$arm\t$t\t$n\t$r" | tee -a "$OUT"
  done
 done
done
echo "headline: icount_all done" > "$RUN_DIR/headline.txt"
