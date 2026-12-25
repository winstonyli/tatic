#!/bin/bash
# Each read of the probe timed alone after a gap, beside no neighbour and a 64 MiB stream (patches/k_probe.patch on bf09c866; session item p3): $1 lists the tests (zz_k_each_read). CPUs from F_CPUS ("probe,its core's other,another core's"; default 8,9,10). Windows or WSL2, release. Lines "K ..." to $RUN_DIR/k.txt.
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-k-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-k"; fi
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/k.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 round
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_$1_$2.txt" 2>&1; rc=$?
  grep -aE "^[FGEHIJK]:? |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_$1_$2.txt" | cut -c1-1200 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
for t in ${1:-zz_k_each_read}; do one $t r1; done
cp "$EXE" "$RUN_DIR/probe.exe" 2>/dev/null
echo "k: $(grep -c '^[FGEHIJK] ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
