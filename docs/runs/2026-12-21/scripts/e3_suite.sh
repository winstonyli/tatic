#!/bin/bash
# e3: the whole tatic suite and the pinned typed family (ignored test) on the form kept (the second attempt skipped
# after a cause other than `Kind`). Ran as <scratch>/e3/suite.sh (run.ps1); output <scratch>/e3/suite.txt, fam2.txt.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cargo test -p tatic -j 6 > "$S/e3/suite.txt" 2>&1; rc=$?
cargo test -p tatic -j 6 --lib -- --ignored the_typed_family_is_answered_as_pinned > "$S/e3/fam2.txt" 2>&1 || rc=1
cat "$S/e3/suite.txt" "$S/e3/fam2.txt" > "${RUN_DIR:?}/out_copy.txt"
exit $rc
