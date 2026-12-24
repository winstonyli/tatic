#!/bin/bash
# Backtraces and gaps, spike (patches/z_probe.patch): the y1 cases, the depth where the rerun starts and a diverging call on a thread with room, each with wasmtime's trap backtraces on, off on the small engine (Y_NOBT=small) and off on both; then two rounds of the gap split (a register-only loop, a chase through 256 pages and a compiled call, first and second after a gap of four kinds). $1: test or release; $2 non-empty: the gap rounds only; Windows or WSL. Lines "Y ..." and "Z ..." to $RUN_DIR/z_$1.txt.
P=${1:-release}; FLAG=""; [ "$P" = release ] && FLAG="--release"
if [ -n "$WSL_DISTRO_NAME" ]; then export CARGO_TARGET_DIR="$HOME/tatic-z-target"; else export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-z"; fi
cargo test -j 6 -p tatic --lib --no-run $FLAG 2> "$RUN_DIR/build_$P.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build_$P.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build_$P.log" | head -60 >&2; echo "no exe ($P)" > "$RUN_DIR/headline.txt"; exit 2; }
OUT="$RUN_DIR/z_$P.txt"; { uname -sr; rustc --version; } > "$OUT"; ok=0; all=0
one() { # $1 test, $2 label
  echo "== $1 $2" >> "$OUT"
  timeout 900 "$EXE" $1 --nocapture > "$RUN_DIR/raw_${P}_$1_$3.txt" 2>&1; rc=$?
  grep -aE "^Y |^Z |overflow|panicked|assert|abort|cannot unwind" "$RUN_DIR/raw_${P}_$1_$3.txt" | cut -c1-700 >> "$OUT"
  echo "rc=$rc" >> "$OUT"; all=$((all+1)); [ $rc = 0 ] && ok=$((ok+1))
}
[ -n "$2" ] || for bt in on small both; do
  if [ $bt = on ]; then unset Y_NOBT; else export Y_NOBT=$bt; fi
  for t in zz_y_a zz_y_c zz_z_a; do one $t "(backtraces off: $bt)" $bt; done
done
unset Y_NOBT
one zz_z_b "(round 1)" r1; one zz_z_b "(round 2)" r2
echo "z $P: $(grep -c '^[YZ] ' "$OUT") lines, $ok of $all cases exit 0" > "$RUN_DIR/headline.txt"
