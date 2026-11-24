#!/bin/bash
# floor4x_build.sh <name>: b1 (2026-11-23), builds the church_bv test exe in the xgrid worktree (8482070 plus xgrid.patch,
# plus whatever is applied there: for c1 the embeds fix a5cb874 and 9c09edf) at the sweep profile, and copies it to
# 2026-11-23-floor4x-exes/<name>.exe. Debug info is off: with it the fat-LTO link passed the 12 GB cap (run
# 2026-11-23-floor4x-build-dbg2). The current nightly differs from the one that built the 2026-10-27 exes.
cd "$USERPROFILE/Documents/GitHub/tatic/.claude/worktrees/xgrid" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-floor4x"
E="$LOCALAPPDATA/claude-runs/tatic/2026-11-23-floor4x-exes"
cargo test --profile sweep --test church_bv --no-run -j ${BUILD_J:-10} > "$RUN_DIR/cargo.log" 2>&1 || { tail -n 5 "$RUN_DIR/cargo.log" | cut -c1-300; exit 1; }
exe=$(sed -n 's/.*Executable .*(\(.*church_bv-[0-9a-f]*\.exe\)).*/\1/p' "$RUN_DIR/cargo.log" | tail -1)
[ -n "$exe" ] || { echo "no exe in cargo output"; exit 1; }
cp "$exe" "$E/$1.exe" || exit 1
echo "built $1.exe from $(git rev-parse --short HEAD) with $(git diff --quiet HEAD -- tests && echo nothing || git diff HEAD --stat -- tests | tail -1) on $(rustc -V)"
