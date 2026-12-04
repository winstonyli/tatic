#!/bin/bash
# wd_q_run.sh NAME INPUT.tsv BUDGET THREADS Q(0|1): replays INPUT through the freach4 spike gate at TATIC_GATE_WORK=BUDGET on THREADS
# checker threads via the run wrapper, detached; Q=1 sets TATIC_QUOTIENT (bisimilar occurrences share a position; one quotient.tsv line
# a term in the run's folder), Q=0 is the unshared arm. replay.tsv, split.tsv, pos.tsv land in the run's folder. O4, 2026-12-04
# (copied from wd_run.sh; the counters stay on so both arms are measured the same way).
set -u
NAME=$1; IN=$2; BUDGET=$3; THREADS=$4; Q=${5:-0}
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach4" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach4"
export TATIC_REPLAY_IN="$(cygpath -w "$IN")"
export TATIC_GATE_WORK="$BUDGET" TATIC_REPLAY_THREADS="$THREADS"
[ "$Q" = 1 ] && export TATIC_QUOTIENT=1
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && set "TATIC_WORK_SPLIT=%RUN_DIR%\split.tsv" && set "TATIC_WORK_POS=%RUN_DIR%\pos.tsv" && set "TATIC_QUOTIENT_LOG=%RUN_DIR%\quotient.tsv" && cargo test -p tatic -j 4 --lib f_reach_replay -- --ignored --test-threads 2'
