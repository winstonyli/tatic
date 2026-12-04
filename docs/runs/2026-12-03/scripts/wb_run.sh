#!/bin/bash
# wb_run.sh NAME INPUT.tsv BUDGET THREADS: replays INPUT through the spike gate at TATIC_GATE_WORK=BUDGET on THREADS checker
# threads, via the run wrapper (replay.tsv and split.tsv land in the run's folder). Work-budget analysis, 2026-12-03.
set -u
NAME=$1; IN=$2; BUDGET=$3; THREADS=$4
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach2" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach2"
export TATIC_REPLAY_IN="$(cygpath -w "$IN")"
export TATIC_GATE_WORK="$BUDGET" TATIC_REPLAY_THREADS="$THREADS"
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && set "TATIC_WORK_SPLIT=%RUN_DIR%\split.tsv" && cargo test -p tatic -j 4 --lib f_reach_replay -- --ignored --test-threads 2'
