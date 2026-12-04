#!/bin/bash
# wb_run_main.sh NAME INPUT.tsv THREADS: replays INPUT through main's gate (b9d8b53, worktree freach2-main, 2^21 default) via the run wrapper. Work-budget analysis Q4, 2026-12-03.
set -u
NAME=$1; IN=$2; THREADS=$3
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach2" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach2-main"
export TATIC_REPLAY_IN="$(cygpath -w "$IN")"
export TATIC_REPLAY_THREADS="$THREADS"
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && cd /d ..\freach2-main && cargo test -p tatic -j 4 --lib f_reach_replay -- --ignored --test-threads 2'
