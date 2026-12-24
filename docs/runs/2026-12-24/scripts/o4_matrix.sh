#!/bin/bash
# o4 (m4 again, the probe printing the refusing layer and reason, patches/o_probe.patch): the six multi-argument guarded terms (probe k2_mut of patches/k2_multiarg_mutants.patch) under the source-reading mutants (RT_SRC) and the loosened pairing (RT_PAIR) of patches/f1_rt_mutants.patch, alone and with the lowering mutants (RT_MUT). Rows "src pair mut term verdict diff" to $RUN_DIR/rows.txt; a config whose module does not return inside 120 s is read again without running it (diff=notrun).
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-o"
EXE=$(cargo test -j 6 -p tatic --lib --no-run 2>&1 | sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' | tr '\' '/')
[ -x "$EXE" ] || { echo "no exe" >&2; exit 2; }
OUT="${RUN_DIR:?}/rows.txt"; : > "$OUT"
MUTS="base arg0_clobber_env cond_other cond_temp0 env_to_arg0 fulltable guardall high noguard noguard_full nowrap pos1 siteoff1 skipenv skipset swaparms swapelse swaploads swapthen then_other"
one() { # src pair mut
  local tmp="$RUN_DIR/raw_$1_$2_$3.txt"
  RT_SRC=$1 RT_PAIR=$2 RT_MUT=$3 timeout 120 "$EXE" k2_mut --nocapture > "$tmp" 2>&1
  local rc=$?
  if [ $rc -ne 0 ]; then
    RT_SRC=$1 RT_PAIR=$2 RT_MUT=$3 K2_NORUN=1 timeout 300 "$EXE" k2_mut --nocapture > "$tmp" 2>&1 || echo "FAIL $1 $2 $3 rc=$?" >> "$OUT"
    echo "# $1 $2 $3: first call rc=$rc, read without running" >> "$OUT"
  fi
  sed -n "s/^K2M /$1 $2 $3 /p" "$tmp" >> "$OUT"
}
for s in noown ownlast full; do one $s strict base; one $s loose base; done
for m in $MUTS; do one built loose $m; done
for s in noown full; do for m in noguard noguard_full fulltable; do one $s strict $m; one $s loose $m; done; done
echo "o4: $(grep -vc '^#' "$OUT") rows, $(grep -c ' Accepted ' "$OUT") Accepted, $(grep -c '^FAIL' "$OUT") failed configs" > "$RUN_DIR/headline.txt"
