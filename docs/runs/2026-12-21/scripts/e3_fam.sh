#!/bin/bash
# e3: the pinned typed family (ignored test) with the second attempt tried only after `Kind`; the golden unchanged
# means no verdict, reason, work or size moved. Ran as <scratch>/e3/fam.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cargo test -p tatic -j 6 --lib -- --ignored the_typed_family_is_answered_as_pinned > "$S/e3/fam.txt" 2>&1; rc=$?
grep -a '^test result' "$S/e3/fam.txt" | head -1 > "${RUN_DIR:?}/headline.txt"
exit $rc
