#!/bin/bash
# t5 hp0: the straddle mechanism in seconds: q5 term 3 (= q5 term 0, 56 B/iter, allocs 8,24,24) for one iteration, memory grown to 65536 pages and
# $hp preset to 2^32 - k. Prediction: k=8 Ok hp=48; k=16 trap hp=16; k=32 Ok hp=24; k=24 trap hp=8 (measured the same).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/t5"
for k in 8 16 32 24; do echo "k=$k"; bash "$S/t5_run.sh" 3 1 $(( 4294967296 - k )) 65536; done
