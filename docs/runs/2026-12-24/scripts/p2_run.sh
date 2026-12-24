#!/bin/bash
# p2 spike: the kept segment's untried cases (patches/p2_probe.patch): the gate's work-cap stop on the segment, a panic caught on it and one relayed off it, the thread ending with the fiber alive, a thread that is already a fiber, commit, and what stacker and the kernel read for room there. One process a case; lines "P2 ..." to $RUN_DIR/p2.txt.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-p"
EXE=$(cargo test -j 6 -p tatic --lib --no-run 2> "$RUN_DIR/build.log"; sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/p2.txt"; : > "$OUT"
for t in ${P2_CASES:-zz_p2_a zz_p2_b zz_p2_c zz_p2_d zz_p2_e zz_p2_f zz_p2_g zz_p2_h zz_p2_i}; do
  echo "== $t" >> "$OUT"
  timeout 600 "$EXE" $t --nocapture > "$RUN_DIR/raw_$t.txt" 2>&1; rc=$?
  grep -aE "^P2 |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$t.txt" | cut -c1-500 >> "$OUT"
  echo "rc=$rc" >> "$OUT"
done
echo "p2: $(grep -c '^P2 ' "$OUT") lines, $(grep -c '^rc=0' "$OUT") cases exit 0" > "$RUN_DIR/headline.txt"
