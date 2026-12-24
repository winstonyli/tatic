#!/bin/bash
# y1, spike (patches/y_probe.patch): a second wasmtime engine at the floor limit, called directly from a 1 MiB thread, rerun through call_async on the large engine when the call overflows: its cases, 2000 shallow calls, the depth where the rerun starts and its cost, and 500 calls with busy gaps by it, call_async, the interpreter and a thread with room; with the burst arms of t for the same build. $1: test or release; Windows or WSL. Lines "R ..." and "Y ..." to $RUN_DIR/y_$1.txt.
P=${1:-test}; FLAG=""; [ "$P" = release ] && FLAG="--release"
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-y-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-y"; fi
cargo test -j 6 -p tatic --lib --no-run $FLAG 2> "$RUN_DIR/build_$P.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build_$P.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build_$P.log" | head -60 >&2; echo "no exe ($P)" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/y_$P.txt"; { uname -sr; rustc --version; } > "$OUT"
for t in zz_y_a zz_y_b zz_y_c zz_y_d zz_r_j zz_r_l zz_r_m; do
  echo "== $t" >> "$OUT"
  timeout 600 "$EXE" $t --nocapture > "$RUN_DIR/raw_${P}_$t.txt" 2>&1; rc=$?
  grep -aE "^R |^Y |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_${P}_$t.txt" | cut -c1-500 >> "$OUT"
  echo "rc=$rc" >> "$OUT"
done
echo "y $P: $(grep -c '^[RY] ' "$OUT") lines, $(grep -c '^rc=0' "$OUT") of 7 cases exit 0" > "$RUN_DIR/headline.txt"
