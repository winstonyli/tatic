#!/bin/bash
# The timed probe timed from outside, and the core's speed after the thread waits (patches/k_probe.patch, then patches/m_probe.patch, on 1ec9f0ab; session items r2 and r4): $1 lists the tests (zz_m_outside zz_m_b_after_block zz_m_c_after_neighbour). CPUs from F_CPUS ("probe,its core's other,another core's"; default 8,9,10). Windows, release. Lines "M ..." to $RUN_DIR/m.txt.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-m"
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/m.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
for t in ${1:-zz_m_outside zz_m_b_after_block zz_m_c_after_neighbour}; do
  echo "== $t" >> "$OUT"
  timeout 900 "$EXE" $t --nocapture > "$RUN_DIR/raw_$t.txt" 2>&1; rc=$?
  grep -aE "^M:? |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$t.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
done
echo "m: $(grep -c '^M ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
