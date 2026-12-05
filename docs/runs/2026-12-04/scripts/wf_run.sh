#!/bin/bash
# wf_run.sh NAME INPUT.tsv BUDGET THREADS [CI=1] [Q=1]: replays INPUT through the freach5 spike gate at TATIC_GATE_WORK=BUDGET on THREADS checker
# threads via the run wrapper, detached; replay.tsv, split.tsv, pos.tsv (and quotient.tsv under Q) land in the run's folder. CI=1 sets
# TATIC_WD_CI (each piece's call_indirect handler over its own code's operands' sets only; decision p1); Q=1 sets TATIC_QUOTIENT (bisimilar
# occurrences share a position). Empty CI or Q leaves the variable unset. P1 spike (freach5), 2026-12-04; from wd_run.sh and wd_q_run.sh.
set -u
NAME=$1; IN=$2; BUDGET=$3; THREADS=$4; CI=${5:-}; Q=${6:-}
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach5" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach5"
export TATIC_REPLAY_IN="$(cygpath -w "$IN")"
export TATIC_GATE_WORK="$BUDGET" TATIC_REPLAY_THREADS="$THREADS"
[ -n "$CI" ] && export TATIC_WD_CI=1
[ -n "$Q" ] && export TATIC_QUOTIENT=1
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && set "TATIC_WORK_SPLIT=%RUN_DIR%\split.tsv" && set "TATIC_WORK_POS=%RUN_DIR%\pos.tsv" && set "TATIC_QUOTIENT_LOG=%RUN_DIR%\quotient.tsv" && cargo test -p tatic -j 4 --lib f_reach_replay -- --ignored --test-threads 2'
