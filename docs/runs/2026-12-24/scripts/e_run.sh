#!/bin/bash
# The gap by what interrupted it and beside a busy neighbour (patches/e_probe.patch on b9f22e1b): 2000 spins a cell with the thread's context switches read around each (Windows: from the system process list; Linux: getrusage) and the count, total and longest of its late steps; then the gap with a thread of the probe's own busy on the same core's other CPU, on another core, and nowhere. and with that neighbour reading sets of four sizes on another core (zz_e_c). $1: one test only. The exe is copied to the run folder (zz_e_d is run from there under a kernel trace). Windows or WSL, release. Lines "E ..." to $RUN_DIR/e.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-e-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-e"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/e.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^E |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in ${1:-zz_e_a zz_e_b zz_e_c}; do one $t r1; one $t r2; done
cp "$EXE" "$RUN_DIR/probe.exe" 2>/dev/null
echo "e: $(grep -c '^E ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
