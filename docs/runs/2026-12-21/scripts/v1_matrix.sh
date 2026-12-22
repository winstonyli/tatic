#!/bin/bash
# matrix.sh <label> <exe> <term> <which: wasm|jit|both> <d>...: run the t5m probe on term <term> of $S/terms.txt at each d; print "MX label which term d <Q5R line> secs".
# Env passthrough: Q5_CAP (bytes) and Q5_TRAPGROW for the wasm path. Output also appended to $S/matrix_<label>.tsv.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/v1"
label=$1; exe=$2; term=$3; which=$4; shift 4
export Q5_FILE="${Q5_FILE:-$S/terms.txt}" Q5_TERM=$term
for d in "$@"; do
  for w in wasm jit; do
    [ "$which" = both ] || [ "$which" = $w ] || continue
    t0=$(date +%s)
    line=$(Q5_WHICH=$w Q5_D=$d "$exe" --ignored --nocapture t5m 2>&1 | grep -a -E "^Q5R\s(wasm|jit)|panicked" | tr '\n' ' ')
    echo -e "MX\t$label\t$w\t$term\t$d\t$line\tsecs=$(( $(date +%s) - t0 ))" | tee -a "$S/matrix_$label.tsv"
  done
done
echo "matrix $label done" > "${RUN_DIR:?}/headline.txt"
