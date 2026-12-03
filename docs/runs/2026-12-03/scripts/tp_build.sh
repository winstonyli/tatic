#!/bin/bash
# tp_build.sh (2026-12-03, cleanup throughput survey TP): builds church-bv at the sweep profile (the gate's exes) with line tables
# into $LOCALAPPDATA/cargo-targets/tatic-tp, from the worktree it is run in. Usage: tp_build.sh (inside run.ps1 -Kind profile)
cd "$(git rev-parse --show-toplevel)" || exit 2
echo "building at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)"
CARGO_PROFILE_SWEEP_DEBUG=line-tables-only CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-tp" cargo build --profile sweep -j 10 -p church-bv || exit 1
ls -l "$LOCALAPPDATA/cargo-targets/tatic-tp/sweep/church-bv.exe" "$LOCALAPPDATA/cargo-targets/tatic-tp/sweep/church_bv.pdb"
