#!/bin/bash
# interleaved A/B: per term, 8 invocations of each arm (2 rounds each), order alternating
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q3/os"
OUT="${1:-$S/timed.tsv}"
: > "$OUT"
echo "defender_rtp $(powershell -NoProfile -Command '(Get-MpComputerStatus).RealTimeProtectionEnabled')" | tee -a "$OUT.meta"
echo "cpu_total_before $(powershell -NoProfile -Command '(Get-Counter "\Processor(_Total)\% Processor Time" -SampleInterval 2 -MaxSamples 2).CounterSamples[-1].CookedValue')" | tee -a "$OUT.meta"
declare -A N=([factorial]=3500000 [fib]=300000 [gcd]=4000000 [sum]=1500000 [straight_line]=5000000 [inc]=5000000)
for r in 1 2 3 4 5 6 7 8; do
 for t in factorial fib gcd sum straight_line inc; do
  if [ $((r % 2)) -eq 1 ]; then order="A B"; else order="B A"; fi
  for arm in $order; do
   line=$("$S/q3_$arm.exe" $t run 2 ${N[$t]} | grep '^RESULT')
   echo -e "$r\t$arm\t$line" >> "$OUT"
  done
 done
done
echo "cpu_total_after $(powershell -NoProfile -Command '(Get-Counter "\Processor(_Total)\% Processor Time" -SampleInterval 2 -MaxSamples 2).CounterSamples[-1].CookedValue')" | tee -a "$OUT.meta"
echo "headline: timed_ab done, see $OUT" > "$RUN_DIR/headline.txt"
