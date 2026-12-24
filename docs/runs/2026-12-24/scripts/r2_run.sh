#!/bin/bash
# r2 and the survey of q, spike (patches/r2_probe.patch): the same cases through a kept worker thread and through wasmtime's call_async on its own fiber, from a 1 MiB thread; then 2000 shallow calls by each, and on a thread with room. One process a case; lines "R ..." to $RUN_DIR/r2.txt.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-r"
EXE=$(cargo test -j 6 -p tatic --lib --no-run 2> "$RUN_DIR/build.log"; sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/r2.txt"; : > "$OUT"
for t in zz_r_a zz_r_b zz_r_c zz_r_d zz_r_e zz_r_f zz_r_g zz_r_h zz_r_i zz_r_j zz_r_k zz_r_l; do
  echo "== $t" >> "$OUT"
  timeout 600 "$EXE" $t --nocapture > "$RUN_DIR/raw_$t.txt" 2>&1; rc=$?
  grep -aE "^R |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$t.txt" | cut -c1-500 >> "$OUT"
  echo "rc=$rc" >> "$OUT"
done
echo "r2: $(grep -c '^R ' "$OUT") lines, $(grep -c '^rc=0' "$OUT") cases exit 0" > "$RUN_DIR/headline.txt"
