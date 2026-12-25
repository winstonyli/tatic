#!/bin/bash
# The fiber's last milliseconds and the gap by its longest interruption (patches/d_probe.patch on 97f98e3e): a deep call on the fiber against a direct call on a new thread timed with and without the thread's making and freeing; then 2000 spins a cell, the first probe after each binned by the spin's longest step between clock reads (and, Linux, by the thread's context switches), free and pinned. Windows or WSL, release. Lines "D ..." to $RUN_DIR/d.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-d-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-d"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/d.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^D |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-900 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in zz_d_a zz_d_b; do one $t r1; one $t r2; done
echo "d: $(grep -c '^D ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
