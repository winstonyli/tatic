#!/bin/bash
# r3: builds the spike tree's lib test exe (spike-r3, patch docs/superpowers/spikes/2026-12-20-r3-entry-wrap-spike.patch)
# and copies it to the r3 scratch folder as spike.exe. Usage (through run.ps1): bash r3_build.sh
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/r3"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-spike-r3"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/spike-r3" || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build.txt" 2>&1 || { tail -5 "$S/build.txt"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/spike.exe" || exit 1
echo "built: $exe" > "${RUN_DIR:?}/headline.txt"
