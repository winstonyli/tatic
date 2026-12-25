#!/bin/bash
# The gap beside a neighbour on another core by what the neighbour does, by the pages the probe's lines lie in and by the gap's length (patches/g_probe.patch on 5bf052ad; session items k2 and k3): $1 lists the tests (default zz_g_neighbour_kinds; also zz_g_b_pages_and_length). CPUs from F_CPUS ("probe,its core's other,another core's"; default 8,9,10). The exe is copied to the run folder (zz_g_d_for_trace is run from there under a kernel trace). Windows, release. Lines "G ..." to $RUN_DIR/g.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-g-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-g"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/g.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^[FGE] |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in ${1:-zz_g_neighbour_kinds}; do one $t r1; done
cp "$EXE" "$RUN_DIR/probe.exe" 2>/dev/null
echo "g: $(grep -c '^[FGE] ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
