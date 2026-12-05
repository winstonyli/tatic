#!/bin/bash
# wf_build.sh NAME: builds the freach5 spike's test executables (tatic lib tests, tatic-wasm lib tests) into the spike's own target dir via the run
# wrapper, detached (-j 4). P1 spike (freach5), 2026-12-04.
set -u
NAME=$1
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/freach5" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-freach5"
export MSYS2_ARG_CONV_EXCL='*'
powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name "$NAME" -Affinity CFF -MaxMemGB 12 -Detach \
  -Command 'cargo test -p tatic -p tatic-wasm -j 4 --lib --no-run'
