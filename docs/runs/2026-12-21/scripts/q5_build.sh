#!/bin/bash
# q5: apply the probe edits (k_ed.py then q5_ed.py) to the worktree, build the lib test exe, copy it to scratch.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q5m"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_f214cccb-88a-2"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-q5m"
cd "$T" || exit 2
python -P "$T/docs/runs/2026-12-21/scripts/k_ed.py" "$T" < /dev/null || exit 2
python -P "$S/q5_ed.py" "$T" "$S/q5_block.rs.txt" < /dev/null || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build.txt" 2>&1 || { tail -30 "$S/build.txt"; exit 1; }
grep -aq "Compiling tatic " "$S/build.txt" || { echo "no Compiling tatic"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/q5_tests.exe" || exit 1
echo "q5 build ok: $exe" > "${RUN_DIR:?}/headline.txt"
