#!/bin/bash
# k probe: add k3_wat to the already-edited tree, rebuild, copy the exe as k_tests2.exe, print the WAT of K3 terms 2, 3 and 4.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_b9c03cd8-1b6-2"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ksurvey"
cd "$T" || exit 2
python -P "$S/k_ed2.py" "$T" "$S/k3_wat.rs.txt" < /dev/null || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build2.txt" 2>&1 || { tail -30 "$S/build2.txt"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build2.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/k_tests2.exe"
for i in 2 3; do K3_TERM=$i "$S/k_tests2.exe" --ignored --nocapture k3_wat > "$S/out_k3w_$i.txt" 2>&1; done
echo "k3w done" > "${RUN_DIR:?}/headline.txt"
