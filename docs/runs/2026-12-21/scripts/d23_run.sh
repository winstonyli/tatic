#!/bin/bash
# d2, d3: the temporary probe of d23_ed.py (on b3_ed.py's `on` arm) over the typed family, pipeline alone.
# Output <scratch>/d/out.txt; edits reverted with git. <scratch>/b3/ed.py is
# b3_ed.py and <scratch>/d/ed.py is d23_ed.py; out.txt was copied to the run's folder as d23_out.txt afterwards. Ran as <scratch>/d/run.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cd "$T" || exit 2
python -P "$S/b3/ed.py" "$T" on < /dev/null && python -P "$S/d/ed.py" "$T" < /dev/null && cargo test -p tatic -j 6 --lib -- --ignored --nocapture b3_family_compile > "$S/d/out.txt" 2>&1; rc=$?
git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
echo "d2: $(grep -ac '^D2' "$S/d/out.txt") attempts; d3: $(grep -ac '^D3' "$S/d/out.txt") terms; rc=$rc" > "${RUN_DIR:?}/headline.txt"
exit $rc
