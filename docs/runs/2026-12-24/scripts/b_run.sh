#!/bin/bash
# The built short-thread path, timed (patches/b_probe.patch on 4710fd58): a burst of calls by each way in, the depth where the rerun starts and what it costs, a diverging call, a first call (install) from each kind of thread and the second instance's first call; then two rounds of the gap split on a thread with room. $1 non-empty: the gap rounds only; Windows or WSL, release. Lines "B ..." to $RUN_DIR/b.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-b-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-b"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/b.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 label
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^B |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-700 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
[ -n "$1" ] || for t in zz_b_a zz_b_b zz_b_c zz_b_d; do one $t r1; one $t r2; done
one zz_b_e r1; one zz_b_e r2
echo "b: $(grep -c '^B ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
