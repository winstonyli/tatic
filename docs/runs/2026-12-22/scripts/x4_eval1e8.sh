#!/bin/bash
# x4: rerun eval at depth 10^8 for the three terms whose first grid row timed out at 240 s under machine load
# (t0, t2 on the no-spike exe, t9 on the spike exe), one process each, 900 s limit, wall seconds logged.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/x4"
OUT="$S/eval1e8.txt"; : > "$OUT"
for spec in "t0_root_tail_self x4_nospike.exe" "t2_cps_closure_chain x4_nospike.exe" "t9_name_in_inner_lam_k3t20 x4_spike.exe"; do
  set -- $spec
  src=$(grep "^$1" "$S/terms.tsv" | cut -f2)
  SECONDS=0
  X4_SRC="$src" X4_THREAD=big X4_WHICH=eval X4_D=100000000 timeout 900 "$S/$2" --ignored --nocapture x4_depth > "$S/tmp_e.txt" 2>&1
  rc=$?
  echo "$1 rc=$rc wall=${SECONDS}s $(grep -a '^X4R' "$S/tmp_e.txt" | head -1)" >> "$OUT"
done
echo "eval 1e8: $(wc -l < "$OUT") rows" > "${RUN_DIR:-$S}/headline.txt"
rm -f "$S/tmp_e.txt"
