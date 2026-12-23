#!/bin/bash
# b3 points2: bisect the last right depth of straddle terms 0 (224 B per iteration) and 1 (248 B) near cap/bytes, where the
# new allocator's 65535-page cap is reached. Rows go to new_points2.txt in the scratch dir.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/b3"
export Q5_FILE="$S/terms.txt" Q5_WHICH=wasm
out="$S/new_points2.txt"; : > "$out"
run() { Q5_TERM=$1 Q5_D=$2 "$S/t5m.exe" --ignored --nocapture --exact t5m 2>&1 | grep -a "^Q5R" | tee -a "$out"; }
ok() { run $1 $2 | grep -q "Ok("; }
for spec in "0 224" "1 248"; do
  set -- $spec; t=$1; p=$(( 4294901760 / $2 )); lo=$((p-3000)); hi=$((p+3000))
  if ok $t $lo && ! ok $t $hi; then
    while [ $((hi-lo)) -gt 1 ]; do m=$(( (lo+hi)/2 )); if ok $t $m; then lo=$m; else hi=$m; fi; done
    echo "B3B	$t	last_ok=$lo	first_trap=$hi" | tee -a "$out"
  else echo "B3B	$t	bracket $lo..$hi wrong" | tee -a "$out"; fi
done
echo "b3 points2: $(grep -c '^Q5R' "$out") rows; $(grep '^B3B' "$out" | tr '\n\t' '; ')" > "${RUN_DIR:?}/headline.txt"
