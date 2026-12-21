#!/bin/bash
# k3: each (term, d, engine) in its own process of the probe exe; prints one line per run: term d which exit-code, then the K3R lines.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k"
EXE="$S/k_tests3.exe"
OUT="$S/out_k3_depth.txt"
: > "$OUT"
terms="${K3_TERMS_LIST:-0 8 19 20 21}"
ds="${K3_DS:-100 1000 10000 100000 1000000}"
for t in $terms; do
  for d in $ds; do
    for w in jit eval; do
      K3_TERM=$t K3_D=$d K3_WHICH=$w timeout 120 "$EXE" --ignored --nocapture k3_depth > "$S/tmp_k3.txt" 2>&1
      rc=$?
      echo "RUN term=$t d=$d which=$w rc=$rc" >> "$OUT"
      grep -a "^K3R" "$S/tmp_k3.txt" >> "$OUT"
      if [ $rc -ne 0 ]; then grep -a -i -E "overflow|panicked|signal|error" "$S/tmp_k3.txt" | head -3 >> "$OUT"; fi
    done
  done
done
echo "k3 grid done: $(grep -c '^RUN' "$OUT") runs" > "${RUN_DIR:?}/headline.txt"
