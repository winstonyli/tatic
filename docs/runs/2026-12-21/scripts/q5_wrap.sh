#!/bin/bash
# q5 wrap: per term, wasm at d = 1e8 and at d_n = ceil(n * 2^32 / b) + 2 (just past the n-th 4 GiB wrap of the bump pointer), n = 1.. until the
# first non-Ok or NMAX; then the JIT engine at the same d values that were run. b = bytes per iteration from the grid (hp at 1e7 / 1e7).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q5m"
EXE="$S/q5_tests.exe"
OUT="$S/out_wrap.txt"
export Q5_FILE="$S/q5_terms.txt"
: > "$OUT"
run() { # term d which
  t0=$(date +%s)
  Q5_TERM=$1 Q5_D=$2 Q5_WHICH=$3 timeout 1500 "$EXE" --ignored --nocapture q5_run > "$S/tmp_wrap.txt" 2>&1
  rc=$?
  echo "RUN term=$1 d=$2 which=$3 rc=$rc secs=$(( $(date +%s) - t0 ))" >> "$OUT"
  grep -a "^Q5R" "$S/tmp_wrap.txt" >> "$OUT"
  if [ $rc -ne 0 ]; then grep -a -i -E "overflow|panicked|signal|error" "$S/tmp_wrap.txt" | head -3 >> "$OUT"; fi
  grep -a "^Q5R" "$S/tmp_wrap.txt" | grep -avq "warm" && grep -a "^Q5R" "$S/tmp_wrap.txt" | grep -av "warm" | grep -aq "Ok(" && return 0
  return 1
}
for spec in "0:56:14" "10:112:14" "1:32:3" "2:32:3" "3:8:3" "11:8:3"; do
  IFS=: read t b nmax <<< "$spec"
  run $t 100000000 wasm
  for n in $(seq 1 $nmax); do
    d=$(( (n * 4294967296 + b - 1) / b + 2 ))
    run $t $d wasm || break
  done
done
echo "q5 wrap done: $(grep -c '^RUN' "$OUT") runs" > "${RUN_DIR:?}/headline.txt"
