#!/bin/bash
# k probe: append K3 terms (k3_more.txt) to the edited tree, rebuild, copy the exe as k_tests3.exe, run k3_compile.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_b9c03cd8-1b6-2"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ksurvey"
cd "$T" || exit 2
python -P "$S/k_ed3.py" "$T" "$S/k3_more.txt" < /dev/null || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build3.txt" 2>&1 || { tail -30 "$S/build3.txt"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build3.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/k_tests3.exe"
"$S/k_tests3.exe" --ignored --nocapture k3_compile > "$S/out_k3c3.txt" 2>&1
echo "k3c3: $(grep -ac '^K3C' "$S/out_k3c3.txt") rows" > "${RUN_DIR:?}/headline.txt"
