#!/bin/bash
# wd_run.sh NAME INPUT.tsv BUDGET THREADS [CI=1] [SIZES=1]: replays INPUT through the freach4 spike gate (wd counters: T, E, O lines
# beside the n2n3 ones) at TATIC_GATE_WORK=BUDGET on THREADS checker threads via the run wrapper, detached; replay.tsv, split.tsv and
# pos.tsv land in the run's folder. CI=1 sets TATIC_WD_CI (the falsifier: the machine's call_indirect handler is built over the
# entry's own operands' sets only). Copied from wc_run.sh, repointed to freach4. O3, 2026-12-04.
set -u
NAME=$1; IN=$2; BUDGET=$3; THREADS=$4; CI=${5:-}; SIZES=${6:-}
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach4" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach4"
export TATIC_REPLAY_IN="$(cygpath -w "$IN")"
export TATIC_GATE_WORK="$BUDGET" TATIC_REPLAY_THREADS="$THREADS"
[ -n "$CI" ] && export TATIC_WD_CI=1
[ -n "$SIZES" ] && export TATIC_WORK_SIZES=1
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'set "TATIC_REPLAY_OUT=%RUN_DIR%\replay.tsv" && set "TATIC_WORK_SPLIT=%RUN_DIR%\split.tsv" && set "TATIC_WORK_POS=%RUN_DIR%\pos.tsv" && cargo test -p tatic -j 4 --lib f_reach_replay -- --ignored --test-threads 2'
