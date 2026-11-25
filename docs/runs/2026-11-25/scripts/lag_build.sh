#!/bin/bash
# T2 of the lagged-machine plan (2026-11-25): builds church-bv at the sweep profile for main (the merge base, from the
# main checkout, its own target dir) and for the lag branch (this worktree), copies them to
# %LOCALAPPDATA%\claude-runs\tatic\2026-11-25-lag-exes\{main,lag}.exe, and builds tools/runs for streams_ab.sh.
# Usage: lag_build.sh <main checkout> <lag worktree>
X="$LOCALAPPDATA/claude-runs/tatic/2026-11-25-lag-exes"; mkdir -p "$X"
build() { # <tree> <target dir> <name>
  (cd "$1" && CARGO_TARGET_DIR="$2" cargo build --profile sweep -j 8 -p church-bv && cp "$2/sweep/church-bv.exe" "$X/$3.exe" &&
    echo "built $3.exe at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)" | tee -a "$X/built.txt")
}
build "$1" "$LOCALAPPDATA/cargo-targets/tatic-lag-main" main || exit 1
build "$2" "$LOCALAPPDATA/cargo-targets/tatic-lag" lag || exit 1
# tools/runs builds from the main checkout (in the worktree, nested inside it, cargo took it for a workspace member); its
# source is the same on both. Copied to where streams_ab.sh looks for it
(cd "$1/tools/runs" && CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-lag-runs" cargo build --release -j 8) && mkdir -p "$2/tools/runs/target/release" &&
  cp "$LOCALAPPDATA/cargo-targets/tatic-lag-runs/release/runs.exe" "$2/tools/runs/target/release/" || exit 1
echo "built main.exe and lag.exe, and runs.exe" > "$RUN_DIR/headline.txt"
