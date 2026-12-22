#!/bin/bash
# y1: run the golden WAT test and the tatic lib suite (non-ignored) on the prototype, to count the goldens that move
# and the tests that fail. cargo -j 6, own target dir (CARGO_TARGET_DIR), one cargo at a time.
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_49b83e0c-bb6-3" || exit 1
echo "== golden_wat"
cargo test -j 6 -p tatic --test golden_wat 2>&1 | grep -E "^(test |failures|---- |.*panicked|test result|error)" | head -80
echo "== lib suite"
cargo test -j 6 -p tatic --lib 2>&1 | grep -E "^(test .*FAILED|failures:|test result|error)" | head -120
echo "tests done"
