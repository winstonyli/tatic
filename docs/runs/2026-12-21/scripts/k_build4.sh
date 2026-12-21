#!/bin/bash
# k probe: add k3_trap, rebuild, copy the exe as k_tests3.exe (replacing it; it holds every K3 term), then bisect the depths.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_b9c03cd8-1b6-2"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ksurvey"
cd "$T" || exit 2
python -P "$S/k_ed4.py" "$T" "$S/k3_trap.rs.txt" k3_trap < /dev/null || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build4.txt" 2>&1 || { tail -30 "$S/build4.txt"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build4.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/k_tests3.exe"
OUT="$S/out_k3_bisect.txt"
: > "$OUT"
for spec in "0:20000 30000 40000 60000 80000" "19:1500 2000 3000 4000 6000 8000" "20:1500 2000 3000 4000 6000 8000" "21:1500 2000 3000 4000 6000 8000"; do
  t=${spec%%:*}; for d in ${spec#*:}; do
    for w in jit; do
      K3_TERM=$t K3_D=$d K3_WHICH=$w timeout 120 "$S/k_tests3.exe" --ignored --nocapture k3_depth 2>&1 | grep -a "^K3R" | grep -av warm >> "$OUT"
    done
    K3_TERM=$t K3_D=$d timeout 120 "$S/k_tests3.exe" --ignored --nocapture k3_trap 2>&1 | grep -a "^K3T" >> "$OUT"
  done
done
for t in 0 19; do K3_TERM=$t K3_D=1000000 timeout 120 "$S/k_tests3.exe" --ignored --nocapture k3_trap 2>&1 | grep -a "^K3T" >> "$OUT"; done
echo "k3 bisect: $(grep -c . "$OUT") lines" > "${RUN_DIR:?}/headline.txt"
