#!/bin/bash
# o3 spike: a short thread's calls on one kept stack segment (a fiber, patches/o_probe.patch): four behaviour cases, then 2000 shallow calls kept, interpreted (l1) and on a thread with room, and empty stacker::grow calls by segment size. One process a case; lines "O3 ..." to $RUN_DIR/o3.txt.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-o"
EXE=$(cargo test -j 6 -p tatic --lib --no-run 2>&1 | sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' | tr '\' '/')
[ -x "$EXE" ] || { echo "no exe" >&2; exit 2; }
OUT="${RUN_DIR:?}/o3.txt"; : > "$OUT"
for t in zz_o3_a zz_o3_b zz_o3_c zz_o3_d zz_o3_e zz_o3_f zz_o3_g zz_o3_h; do
  echo "== $t" >> "$OUT"
  timeout 300 "$EXE" $t --nocapture > "$RUN_DIR/raw_$t.txt" 2>&1; rc=$?
  grep -aE "^O3 |overflow|panicked|assert" "$RUN_DIR/raw_$t.txt" | cut -c1-400 >> "$OUT"
  echo "rc=$rc" >> "$OUT"
done
echo "o3: $(grep -c '^O3 ' "$OUT") lines, $(grep -c '^rc=0' "$OUT") of 8 cases exit 0" > "$RUN_DIR/headline.txt"
