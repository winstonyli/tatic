#!/bin/bash
# b3 points: run the three t5 straddle terms on the new allocator (b417adcc + own-name spike) at the survey's points,
# then bisect each term's last right depth. Rows (Q5R) go to new_points.txt in the scratch dir.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/b3"
export Q5_FILE="$S/terms.txt" Q5_WHICH=wasm
out="$S/new_points.txt"; : > "$out"
run() { Q5_TERM=$1 Q5_D=$2 "$S/t5m.exe" --ignored --nocapture --exact t5m 2>&1 | grep -a "^Q5R" | tee -a "$out"; }
ok() { run $1 $2 | grep -q "Ok("; }
Q5_WHICH=compile "$S/t5m.exe" --ignored --nocapture --exact t5m 2>&1 | grep -a "^Q5C" | cut -c1-120 | tee -a "$out"
for spec in "2 53687091" "0 38347922" "1 51955249"; do
  set -- $spec; t=$1; r=$2
  run $t $r; run $t $((r+1)); run $t $((r+2)); run $t $((2*r))
  lo=$(( r - r/65536 - 3000 )); hi=$r
  if ok $t $lo; then
    while [ $((hi-lo)) -gt 1 ]; do m=$(( (lo+hi)/2 )); if ok $t $m; then lo=$m; else hi=$m; fi; done
    echo "B3B	$t	last_ok=$lo	first_trap=$hi" | tee -a "$out"
  else echo "B3B	$t	lo $lo not ok" | tee -a "$out"; fi
done
echo "b3 points: $(grep -c '^Q5R' "$out") rows, $(grep -c 'Ok(' "$out") Ok, $(grep -c 'Err' "$out") Err" > "${RUN_DIR:?}/headline.txt"
