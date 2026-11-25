#!/bin/bash
# r1 (2026-11-24): builds main's church-bv binary at the sweep profile and copies it to 2026-11-24-r1-exes/<name>.exe,
# for the serving-budget gate A/B (a = main before the change, b = after); t1 reused it with EXES=2026-11-24-t1-exes and
# SRC=<a worktree at main> and TARGET=<its own target dir> for its a (in the shared one cargo took the worktree as fresh
# and copied b again). Usage: [SRC=<tree>] [TARGET=<dir>] [EXES=<folder>] r1_build.sh <name>
cd "${SRC:-$USERPROFILE/Documents/GitHub/tatic}" || exit 2
export CARGO_TARGET_DIR="${TARGET:-$LOCALAPPDATA/cargo-targets/tatic-r1}"
X="$LOCALAPPDATA/claude-runs/tatic/${EXES:-2026-11-24-r1-exes}"
mkdir -p "$X"
cargo build --profile sweep -j ${BUILD_J:-10} -p church-bv || exit 1
cp "$CARGO_TARGET_DIR/sweep/church-bv.exe" "$X/$1.exe" || exit 1
echo "built $1.exe at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)"
