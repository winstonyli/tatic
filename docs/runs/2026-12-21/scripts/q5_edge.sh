#!/bin/bash
# q5 edge: the iterations around the third 4 GiB wrap of terms 0 (56 B/iter) and 10 (112 B/iter), wasm direct and JitEngine::apply.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q5m"
EXE="$S/q5_tests.exe"
OUT="$S/out_edge.txt"
export Q5_FILE="$S/q5_terms.txt"
: > "$OUT"
run() {
  t0=$(date +%s)
  Q5_TERM=$1 Q5_D=$2 Q5_WHICH=$3 timeout 1500 "$EXE" --ignored --nocapture q5_run > "$S/tmp_edge.txt" 2>&1
  rc=$?
  echo "RUN term=$1 d=$2 which=$3 rc=$rc secs=$(( $(date +%s) - t0 ))" >> "$OUT"
  grep -a "^Q5R" "$S/tmp_edge.txt" >> "$OUT"
  if [ $rc -ne 0 ]; then grep -a -i -E "overflow|panicked|signal|error" "$S/tmp_edge.txt" | head -3 >> "$OUT"; fi
}
for d in 115043766 115043767 115043768; do run 10 $d wasm; done
for d in 100000000 115043766 115043768; do run 10 $d jit; done
for d in 230087533 230087534 230087535; do run 0 $d wasm; done
for d in 100000000 230087533 230087535; do run 0 $d jit; done
echo "q5 edge done: $(grep -c '^RUN' "$OUT") runs" > "${RUN_DIR:?}/headline.txt"
