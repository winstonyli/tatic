#!/bin/bash
# c3, c4: the temporary probes of c34_ed.py on the z1 tree: the six h2 templates typed, and one line per second attempt
# over the typed family. Output <scratch>/c/out.txt; edits reverted with git. six.txt is the source column of
# c3_six.tsv; <scratch>/b3/ed.py is b3_ed.py. The headline's counts are one short each (a first line shares the harness's). Ran as <scratch>/c/run.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cd "$T" || exit 2
python -P "$S/b3/ed.py" "$T" on < /dev/null && python -P "$S/c/ed.py" "$T" "$S/c/six.txt" < /dev/null && cargo test -p tatic -j 6 --lib -- --ignored --nocapture --test-threads 1 c3_six_typed b3_family_compile > "$S/c/out.txt" 2>&1; rc=$?
git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
echo "c3: $(grep -ac '^C3' "$S/c/out.txt") rows; c4: $(grep -ac '^C4' "$S/c/out.txt") attempts; rc=$rc" > "${RUN_DIR:?}/headline.txt"
exit $rc
