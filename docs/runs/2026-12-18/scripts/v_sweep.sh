#!/bin/bash
# v2 sweep: the corpora of 2026-12-17-grouping-t1-built (same tests, same order, same accumulated environment) under one
# prototype arm (TATIC_V_ARM) of the probe-v tree; all output to stdout, replay.tsv and watp/ in the run's folder.
# Usage: v_sweep.sh <probe tree> <next-f tree> <arm>
set -u
tree="$1"; nf="$(cygpath -w "$2")"; arm="$3"
cd "$tree" || exit 2
out="$(cygpath -w "${RUN_DIR:?}")"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export TATIC_V_ARM="$arm" TATIC_V_LOG=1
t() { echo "### $1 family=${TATIC_T14_FAMILY:-} file=${TATIC_H4_FILE:-}"; cargo test -p tatic -j 6 --lib -- --ignored --nocapture --test-threads 1 "$1" 2>&1 || fail=1; }
fail=0
export TATIC_H4_MODE=0 TATIC_T14_FAMILY=file TATIC_J_SITES=1
export TATIC_H4_FILE="$nf\docs\runs\2026-12-17\p4-six-expansions.tsv"; t j_probe
export TATIC_H4_FILE="$nf\docs\runs\2026-12-17\p4-six-terms.tsv"; t j_probe
unset TATIC_J_SITES; t h2_arms
export TATIC_H4_FILE="$nf\docs\runs\2026-12-15\arms-templates-lost.tsv"; t h2_arms
export TATIC_T14_FAMILY=h2tpl; t h2_arms
export TATIC_T14_FAMILY=m1tpl; t h2_arms
export TATIC_TRACE_IN="$nf\docs\runs\2026-12-11\census-fr.tsv" TATIC_REPLAY_IN="$nf\docs\runs\2026-12-11\census-fr.tsv"
export TATIC_REPLAY_PIPELINE=1 TATIC_REPLAY_OUT="$out\replay.tsv"; t census_replay
export TATIC_PROBE_WAT="$out\watp"; t g1_probe
t census_containment
export TATIC_H2_NOENGINE=1 TATIC_T3_N=3000 TATIC_T3_SEED=21 TATIC_T14_FAMILY=t3; t h2_arms
echo "arm $arm sweep done, fail=$fail" > "${RUN_DIR}/headline.txt"
exit $fail
