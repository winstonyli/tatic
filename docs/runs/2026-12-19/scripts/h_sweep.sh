#!/bin/bash
# h sweep (h2, h3, h4): the typed draw of fuzz family t3 (as g_sweep.sh) and the same number of draws of family t4,
# typed by construction, through the pipeline of the h-probe tree, one arm, sources echoed (h2term), the compiler's
# decline point named in each vtc line. All output to stdout. Tables: h_tab.py.
# Usage: h_sweep.sh <probe tree> <terms> <seed>
set -u
tree="$1"; n="$2"; seed="$3"
cd "$tree" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export TATIC_V_ARM=3 TATIC_V_LOG=1 TATIC_H4_MODE=0 TATIC_H2_NOENGINE=1 TATIC_H2_ONEARM=1 TATIC_G_ETA=1 TATIC_H2_ECHO=1
t() { echo "### $1 family=${TATIC_T14_FAMILY:-} typed=${TATIC_T3_TYPED:-0}"; cargo test -p tatic -j 6 --lib -- --ignored --nocapture --test-threads 1 "$1" 2>&1 || fail=1; }
fail=0
export TATIC_T3_N="$n" TATIC_T3_SEED="$seed" TATIC_T3_TYPED=1 TATIC_T14_FAMILY=t3; t h2_arms
unset TATIC_T3_TYPED; export TATIC_T14_FAMILY=t4; t h2_arms
echo "h sweep done, fail=$fail" > "${RUN_DIR:?}/headline.txt"
exit $fail
