#!/bin/bash
# g3: the eight family terms that stay `OwnName` with the own-name spike and the entry wrap (a2 patch, SPIKE_WRAP=1),
# each wrapped attempt's own decline printed (g3_ed.py). The patch is applied by hand first (git apply); eight.tsv is those rows of
# p_k1_moved.tsv with their sources from the rerun's dump. Patch and edits reverted with git. Output <scratch>/g3/out.txt.
# Ran as <scratch>/g3/run.sh (run.ps1); <scratch>/g3/ed.py is g3_ed.py.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping" SPIKE_WRAP=1
cd "$T" || exit 2
python -P "$S/g3/ed.py" "$T" "$S/g3/eight.tsv" < /dev/null && cargo test -p tatic -j 6 --lib -- --ignored --nocapture --test-threads 1 g3_eight > "$S/g3/out.txt" 2>&1; rc=$?
git checkout -- crates && rm -f crates/tatic/src/gate/tests/self_ref_spike.rs
echo "g3: $(grep -ac '^G3T.*[^t]$' "$S/g3/out.txt") lines; rc=$rc" > "${RUN_DIR:?}/headline.txt"
exit $rc
