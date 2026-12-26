#!/bin/bash
# The core's cycle counters read beside the probe (patches/k_probe.patch, then m_probe.patch, then n_probe.patch, on c3905948; session items s2 to s4): $1 lists the tests (default zz_n_b_cycles zz_n_c_code; also zz_n_a_pru). CPUs from F_CPUS ("probe,its core's other,another core's"; default 8,9,10). Windows, release. Lines "N ..." to $RUN_DIR/n.txt.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-n"
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/n.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
for t in ${1:-zz_n_b_cycles zz_n_c_code}; do
  echo "== $t" >> "$OUT"
  timeout 900 "$EXE" $t --nocapture > "$RUN_DIR/raw_$t.txt" 2>&1; rc=$?
  grep -aE "^N:? |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$t.txt" | cut -c1-2400 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
done
echo "n: $(grep -c "^N " "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
