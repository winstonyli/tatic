#!/bin/bash
# What empties the core's own caches over a gap, and the neighbour tests again (patches/h_probe.patch on 1d9967ab; session items m2, m4 and m5): $1 lists the tests (zz_h_core_caches, zz_g_neighbour_kinds, zz_g_b_pages_and_length; a name matching none only builds). CPUs from F_CPUS ("probe,its core's other,another core's"; default 8,9,10). The exe is copied to the run folder (zz_g_d_for_trace is run from there under a kernel trace). Windows, release. Lines "H ..." and "G ..." to $RUN_DIR/h.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-h-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-h"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/h.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^[FGEH] |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in ${1:-zz_g_neighbour_kinds}; do one $t r1; done
cp "$EXE" "$RUN_DIR/probe.exe" 2>/dev/null
echo "h: $(grep -c '^[FGEH] ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
