#!/bin/bash
# full tatic suite on the one-source spike
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-osspike"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_f214cccb-88a-1" || exit 9
LOG="$RUN_DIR/suite.log"
date +%s > "$RUN_DIR/t_start"
cargo test -p tatic -j 6 --no-fail-fast > "$LOG" 2>&1
rc=$?
date +%s > "$RUN_DIR/t_end"
grep -E "^test result:" "$LOG" | tail -30
exit $rc
