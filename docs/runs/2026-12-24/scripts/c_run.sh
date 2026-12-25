#!/bin/bash
# The fiber at depth and what a gap costs by pages (patches/c_probe.patch on the commit after c9b754fe): page faults and time of a deep call direct on one thread, direct on a new thread each call and on the fiber; then the gap split with 256 cache lines laid in 4, 64 and 256 pages and (Linux) in one huge page. $1 = cpu: only the gap with the thread's CPU read before and after, free and then pinned to one CPU; any other $1: the gap rounds only; Windows or WSL, release. Lines "C ..." to $RUN_DIR/c.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-c-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-c"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/c.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 label
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^C |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-700 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
if [ "$1" = cpu ]; then one zz_c_c r1; one zz_c_c r2; else
[ -n "$1" ] || for t in zz_c_a; do one $t r1; one $t r2; done
one zz_c_b r1; one zz_c_b r2
fi
echo "c: $(grep -c '^C ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
