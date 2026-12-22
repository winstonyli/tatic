#!/bin/bash
# t5 points: the predicted trap points of the straddle hypothesis (t5_predict.py), one wasm process per point, each of its neighbours:
# term 0 (depth 9, 224 B/iter): lap 2, iteration 38347923; term 1 (depth 10, 248 B/iter): lap 3, iteration 51955250;
# term 2 (depth 3, 80 B/iter): lap 1, iteration 53687092. Prediction: Ok one iteration before, Err MemoryOutOfBounds with hp=16 at it.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/t5"
OUT="$S/out_points.txt"
: > "$OUT"
for spec in "2 53687091" "2 53687092" "0 38347922" "0 38347923" "1 51955249" "1 51955250"; do
  set -- $spec
  t0=$(date +%s)
  echo "RUN term=$1 d=$2" >> "$OUT"
  bash "$S/t5_run.sh" $1 $2 >> "$OUT" 2>&1
  echo "secs=$(( $(date +%s) - t0 ))" >> "$OUT"
done
echo "t5 points done: $(grep -c '^RUN' "$OUT") runs; $(grep -c Err "$OUT") traps" > "${RUN_DIR:?}/headline.txt"
