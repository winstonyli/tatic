#!/bin/bash
# v2 and v3, spike (patches/v_probe.patch): a worker whose hand-off spins before it parks (its cases, 2000 calls in a burst and 500 calls with a busy gap between, at five spin counts), and the round trip of both workers split into the way there, the call and the way back; with the room, call_async and interpreted arms of t for the same build. $1: test or release; Windows or WSL. Lines "R ..." and "V ..." to $RUN_DIR/v_$1.txt.
P=${1:-test}; FLAG=""; [ "$P" = release ] && FLAG="--release"
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-v-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-v"; fi
cargo test -j 6 -p tatic --lib --no-run $FLAG 2> "$RUN_DIR/build_$P.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build_$P.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build_$P.log" | head -60 >&2; echo "no exe ($P)" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/v_$P.txt"; { uname -sr; rustc --version; } > "$OUT"
for t in zz_v_a zz_v_b zz_v_c zz_v_d zz_r_i zz_r_j zz_r_l zz_r_m; do
  echo "== $t" >> "$OUT"
  timeout 600 "$EXE" $t --nocapture > "$RUN_DIR/raw_${P}_$t.txt" 2>&1; rc=$?
  grep -aE "^R |^V |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_${P}_$t.txt" | cut -c1-500 >> "$OUT"
  echo "rc=$rc" >> "$OUT"
done
echo "v $P: $(grep -c '^[RV] ' "$OUT") lines, $(grep -c '^rc=0' "$OUT") of 8 cases exit 0" > "$RUN_DIR/headline.txt"
