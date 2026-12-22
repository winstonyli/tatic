#!/bin/bash
# prints of the baseline/verdict/membership rows and the WAT dump on the one-source spike
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-osspike"
export OS_DUMP_DIR="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/p"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_f214cccb-88a-1" || exit 9
cargo test -p tatic -j 6 --lib -- --include-ignored --nocapture --test-threads 1 print_baseline_rows print_verdict_rows print_membership_rows os_dump > "$RUN_DIR/dump.log" 2>&1
rc=$?
grep -E "BaseRow|^    \(|Member|^test result" "$RUN_DIR/dump.log" | head -150
exit $rc
