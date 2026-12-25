#!/bin/bash
# The gap beside a busy neighbour, arms in three orders with a no-neighbour arm between (patches/f_probe.patch on 0c21bd52; session item j2): the probe on CPU 8, a thread of its own on CPU 9 (same core) or 10 (another core). Windows, release; for a quiet machine under the lease. Lines "F ..." to $RUN_DIR/f.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-f-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-f"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/f.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^F |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in zz_f_neighbour_orders; do one $t r1; done
echo "f: $(grep -c '^F' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
