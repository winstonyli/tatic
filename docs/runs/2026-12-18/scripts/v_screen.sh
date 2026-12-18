#!/bin/bash
# v2 screen: the j probe over the six lost terms and their expansions under each prototype arm (TATIC_V_ARM) of the
# probe-v tree; one file of j rows per arm and corpus in the run's folder. Usage: v_screen.sh <probe tree> <next-f tree> <arms...>
set -u
tree="$1"; nf="$2"; shift 2
cd "$tree" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export TATIC_H4_MODE=0 TATIC_T14_FAMILY=file TATIC_J_SITES=1 TATIC_V_LOG=1
out="${RUN_DIR:-.}"
for arm in "$@"; do
  for f in p4-six-expansions p4-six-terms; do
    TATIC_V_ARM=$arm TATIC_H4_FILE="$(cygpath -w "$nf/docs/runs/2026-12-17/$f.tsv")" \
      cargo test -p tatic --lib -j 6 -- --ignored --nocapture --test-threads 1 j_probe > "$out/arm$arm-$f.log" 2>&1
    echo "arm $arm $f exit $? rows $(grep -c '^j	' "$out/arm$arm-$f.log") retries $(grep -c '^vretry' "$out/arm$arm-$f.log")"
  done
done
echo "screen done" > "$out/headline.txt"
