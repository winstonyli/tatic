#!/bin/bash
# x4: the j probe over the six lost terms' expansions with the gate's work budget at 2^N (TATIC_X_BUDGET_LOG2), under
# the retry arm (TATIC_V_ARM=3) of the probe-x tree so m1gen-2-86 is read; j rows to stdout, wall seconds per pass.
# Usage: x_budget.sh <probe tree> <next-f tree> <N...>
set -u
tree="$1"; nf="$2"; shift 2
cd "$tree" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export TATIC_H4_MODE=0 TATIC_T14_FAMILY=file TATIC_V_ARM=3
export TATIC_H4_FILE="$(cygpath -w "$nf/docs/runs/2026-12-17/p4-six-expansions.tsv")"
for n in "$@"; do
  echo "### budget 2^$n"
  t0=$SECONDS
  TATIC_X_BUDGET_LOG2=$n cargo test -p tatic --lib -j 6 -- --ignored --nocapture --test-threads 1 j_probe 2>&1 | grep -a -E "^(j|jnc)	|test result"
  echo "### budget 2^$n wall $((SECONDS - t0)) s"
done
echo "budgets $* done" > "${RUN_DIR}/headline.txt"
