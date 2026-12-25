#!/bin/bash
# Lines or translations, the loss by the gap's length with the stream's speed counted, and the late steps by the timer resolution (patches/i_probe.patch on af6ee285; session items n2, n3, n4): $1 lists the tests (zz_i_lines_and_rate, zz_i_c_tick). CPUs from F_CPUS ("probe,its core's other,another core's"; default 8,9,10). Windows, release. Lines "I ..." to $RUN_DIR/i.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-i-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-i"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/i.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^[FGEHI] |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in ${1:-zz_g_neighbour_kinds}; do one $t r1; done
cp "$EXE" "$RUN_DIR/probe.exe" 2>/dev/null
echo "i: $(grep -c '^[FGEHI] ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
