#!/bin/bash
# k probe: build the spike + k_ed.py tree's lib test exe, copy it, run k3_compile then k1_arms.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_b9c03cd8-1b6-2"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ksurvey"
cd "$T" || exit 2
python -P "$S/k_ed.py" "$T" < /dev/null || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build.txt" 2>&1 || { tail -30 "$S/build.txt"; exit 1; }
grep -aq "Compiling tatic " "$S/build.txt" || { echo "no Compiling tatic"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/k_tests.exe"
rc=0
"$S/k_tests.exe" --ignored --nocapture k3_compile > "$S/out_k3c.txt" 2>&1 || rc=1
"$S/k_tests.exe" --ignored --nocapture k1_arms > "$S/out_k1.txt" 2>&1 || rc=1
echo "k rc=$rc; K1 rows $(grep -ac '^K1' "$S/out_k1.txt"); K3C rows $(grep -ac '^K3C' "$S/out_k3c.txt")" > "${RUN_DIR:?}/headline.txt"
exit $rc
