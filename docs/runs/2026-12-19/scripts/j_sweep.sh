#!/bin/bash
# j sweep (j2): fuzz family t4 (typed by construction) with comparisons a given percent of its value operators
# (TATIC_T4_CMP), through the pipeline of the j-probe tree, one arm, sources echoed. Tables: h_tab.py.
# Usage: j_sweep.sh <probe tree> <terms> <seed> <percent>
set -u
tree="$1"; n="$2"; seed="$3"; pct="$4"
cd "$tree" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export TATIC_V_ARM=3 TATIC_V_LOG=1 TATIC_H4_MODE=0 TATIC_H2_NOENGINE=1 TATIC_H2_ONEARM=1 TATIC_G_ETA=1 TATIC_H2_ECHO=1
export TATIC_T3_N="$n" TATIC_T3_SEED="$seed" TATIC_T14_FAMILY=t4 TATIC_T4_CMP="$pct"
echo "### h2_arms family=t4 cmp=$pct"
fail=0
cargo test -p tatic -j 6 --lib -- --ignored --nocapture --test-threads 1 h2_arms 2>&1 || fail=1
echo "j sweep done, fail=$fail" > "${RUN_DIR:?}/headline.txt"
exit $fail
