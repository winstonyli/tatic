#!/bin/bash
# wc_run.sh NAME INPUT.tsv BUDGET THREADS [SIZES=1]: replays INPUT through the freach3 spike gate (n2n3 counters) at
# TATIC_GATE_WORK=BUDGET on THREADS checker threads via the run wrapper, detached; replay.tsv, split.tsv and pos.tsv
# (TATIC_WORK_POS: S/G/P/I lines) land in the run's folder. SIZES=1 sets TATIC_WORK_SIZES (term-size walks). N2/N3, 2026-12-04.
set -u
NAME=$1; IN=$2; BUDGET=$3; THREADS=$4; SIZES=${5:-}
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach3" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach3"
export TATIC_REPLAY_IN="$(cygpath -w "$IN")"
export TATIC_GATE_WORK="$BUDGET" TATIC_REPLAY_THREADS="$THREADS"
[ -n "$SIZES" ] && export TATIC_WORK_SIZES=1
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && set "TATIC_WORK_SPLIT=%RUN_DIR%\split.tsv" && set "TATIC_WORK_POS=%RUN_DIR%\pos.tsv" && cargo test -p tatic -j 4 --lib f_reach_replay -- --ignored --test-threads 2'
