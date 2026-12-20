#!/bin/bash
# g sweep (f2, f3): the h2 templates and a typed draw of fuzz family t3 (TATIC_T3_TYPED: only draws well typed at some
# count up to 6 are kept) through the pipeline of the g-probe tree, one arm, each declined term typed only at a higher
# count tried again eta-expanded (TATIC_G_ETA). All output to stdout. Tables: g_tab.py, then e_tab.py on its .flt.
# Usage: g_sweep.sh <probe tree> <typed terms> <seed>
set -u
tree="$1"; n="$2"; seed="$3"
cd "$tree" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export TATIC_V_ARM=3 TATIC_V_LOG=1 TATIC_H4_MODE=0 TATIC_H2_NOENGINE=1 TATIC_H2_ONEARM=1 TATIC_G_ETA=1
t() { echo "### $1 family=${TATIC_T14_FAMILY:-} typed=${TATIC_T3_TYPED:-0}"; cargo test -p tatic -j 6 --lib -- --ignored --nocapture --test-threads 1 "$1" 2>&1 || fail=1; }
fail=0
export TATIC_T14_FAMILY=h2tpl; t h2_arms
export TATIC_T3_N="$n" TATIC_T3_SEED="$seed" TATIC_T3_TYPED=1 TATIC_T14_FAMILY=t3; t h2_arms
echo "g sweep done, fail=$fail" > "${RUN_DIR:?}/headline.txt"
exit $fail
