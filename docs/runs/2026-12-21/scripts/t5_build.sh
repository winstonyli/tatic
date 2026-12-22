#!/bin/bash
# t5 build: build the tatic lib test exe (probe edits already applied to the worktree) into its own target dir and copy it to scratch.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/t5"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_23c77ef7-930-4"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-wrap3"
cd "$T" || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build.txt" 2>&1 || { tail -30 "$S/build.txt"; exit 1; }
grep -aq "Compiling tatic " "$S/build.txt" || { echo "no Compiling tatic"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/t5_tests.exe" || exit 1
echo "t5 build ok: $exe" > "${RUN_DIR:?}/headline.txt"
