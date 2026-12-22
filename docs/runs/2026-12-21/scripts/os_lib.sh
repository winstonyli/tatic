#!/bin/bash
# lib tests only (optional name filters as args) on the spike tree
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-osspike"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_f214cccb-88a-1" || exit 9
cargo test -p tatic -j 6 --lib "$@" > "$RUN_DIR/lib.log" 2>&1
rc=$?
grep -E "^test result|FAILED|^error" "$RUN_DIR/lib.log" | head -60
exit $rc
