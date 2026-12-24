#!/bin/bash
# t2 and t3, spike (patches/t_probe.patch): the timing arms of r2 (worker, call_async at the engine's limit and at 512 KiB, a thread with room, interpreted) and the call_async cases, built in the profile given ($1: test or release), on Windows or in WSL (same script; the target dir is under $HOME in WSL). One process a case; lines "R ..." to $RUN_DIR/t_$1.txt.
P=${1:-test}; FLAG=""; [ "$P" = release ] && FLAG="--release"
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-t-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-t"; fi
cargo test -j 6 -p tatic --lib --no-run $FLAG 2> "$RUN_DIR/build_$P.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build_$P.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build_$P.log" | head -60 >&2; echo "no exe ($P)" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/t_$P.txt"; { uname -sr; rustc --version; } > "$OUT"
for t in zz_r_e zz_r_f zz_r_g zz_r_h zz_r_i zz_r_j zz_r_k zz_r_l zz_r_m; do
  echo "== $t" >> "$OUT"
  timeout 600 "$EXE" $t --nocapture > "$RUN_DIR/raw_${P}_$t.txt" 2>&1; rc=$?
  grep -aE "^R |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_${P}_$t.txt" | cut -c1-500 >> "$OUT"
  echo "rc=$rc" >> "$OUT"
done
echo "t $P: $(grep -c '^R ' "$OUT") lines, $(grep -c '^rc=0' "$OUT") of 9 cases exit 0" > "$RUN_DIR/headline.txt"
