#!/bin/bash
# t5 run: one wasm probe point. Usage: t5_run.sh <term> <d> [HP0 [GROW]]  (term index into q5_terms.txt; d iterations;
# HP0 = initial value of the $hp global as an unsigned number, GROW = pages to grow the memory to before the call).
# Prints the Q5R/Q5G lines. Q5_WAT=1 in the environment also prints the WAT.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/t5"
export Q5_FILE="${Q5_FILE:-$S/q5_terms.txt}"
[ -f "$Q5_FILE" ] || cp "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_23c77ef7-930-4/docs/runs/2026-12-21/q5_terms.txt" "$Q5_FILE"
[ -n "$3" ] && export Q5_HP0="$3"
[ -n "$4" ] && export Q5_GROW="$4"
Q5_TERM=$1 Q5_D=$2 Q5_WHICH=wasm "$S/t5_tests.exe" --ignored --nocapture q5_run 2>&1 | grep -a -E "^Q5R|^Q5G|WATBEGIN|WATEND|^ *\(|^  |panicked"
