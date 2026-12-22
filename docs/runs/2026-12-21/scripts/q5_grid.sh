#!/bin/bash
# q5 grid: each (term, d, engine) in its own process of the probe exe. Output: RUN lines (term d which rc seconds) then the Q5R lines.
# env: Q5_TERMS_LIST, Q5_DS, Q5_WHICHS, Q5_OUT, Q5_TMO
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q5m"
EXE="$S/q5_tests.exe"
OUT="${Q5_OUT:-$S/out_grid.txt}"
export Q5_FILE="$S/q5_terms.txt"
: > "$OUT"
for t in ${Q5_TERMS_LIST:-0 1 2 10 11 3 4}; do
  for d in ${Q5_DS:-1000 10000 100000 1000000 10000000}; do
    for w in ${Q5_WHICHS:-wasm jit eval}; do
      t0=$(date +%s)
      Q5_TERM=$t Q5_D=$d Q5_WHICH=$w timeout ${Q5_TMO:-600} "$EXE" --ignored --nocapture q5_run > "$S/tmp_grid.txt" 2>&1
      rc=$?
      echo "RUN term=$t d=$d which=$w rc=$rc secs=$(( $(date +%s) - t0 ))" >> "$OUT"
      grep -a "^Q5R" "$S/tmp_grid.txt" >> "$OUT"
      if [ $rc -ne 0 ]; then grep -a -i -E "overflow|panicked|signal|error" "$S/tmp_grid.txt" | head -3 >> "$OUT"; fi
    done
  done
done
echo "q5 grid done: $(grep -c '^RUN' "$OUT") runs" > "${RUN_DIR:?}/headline.txt"
