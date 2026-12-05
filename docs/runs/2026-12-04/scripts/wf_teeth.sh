#!/bin/bash
# wf_teeth.sh NAME SUITE CI: runs a suite of the freach5 spike's tests through the run wrapper, detached, 4 test threads; SUITE is `proof` (cargo test
# -p tatic --lib proof::tests, the mutant and control suites of the gate, without the break cases) or `wasm` (cargo test -p tatic-wasm --lib) or
# `break` (the f_reach_break cases only, one test thread, printed) or `triage` (the f_reach_triage tests, which print verdicts instead of asserting them); CI=1 sets TATIC_WD_CI in the environment, CI=0 leaves it unset. The test
# lines land in the run's out.log; wf_teeth_diff.py compares two. P1 spike (freach5), 2026-12-04.
set -u
NAME=$1; SUITE=$2; CI=$3
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach5" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach5"
[ "$CI" = 1 ] && export TATIC_WD_CI=1
export MSYS2_ARG_CONV_EXCL='*'
case "$SUITE" in
  proof) CMD='cargo test -p tatic -j 4 --lib proof::tests -- --test-threads 4 --skip f_reach_break' ;;
  wasm)  CMD='cargo test -p tatic-wasm -j 4 --lib -- --test-threads 4' ;;
  triage) CMD='cargo test -p tatic -j 4 --lib f_reach_triage -- --nocapture --test-threads 1' ;;
  break) CMD='cargo test -p tatic -j 4 --lib f_reach_break -- --nocapture --test-threads 1' ;;
  *) echo "unknown suite $SUITE"; exit 2 ;;
esac
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach -Command "$CMD"
