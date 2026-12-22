#!/bin/bash
# z3: builds the lib test exe of the z3 worktree (41b082bc + x5 probe + z3 counters) into target dir tatic-z3 and runs the ignored
# test named $2 (x5_templates or the_typed_family_is_answered_as_pinned) with output to $1. Usage: bash z3_run.sh <out-file> <test>; run through run.ps1.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/z3"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_49b83e0c-bb6-2"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-z3"
export X5_IN="$S/templates_b2.tsv"
cd "$T" || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build_$2.txt" 2>&1 || { tail -30 "$S/build_$2.txt"; exit 1; }
grep -aq "Compiling tatic " "$S/build_$2.txt" "$S/build_x5_templates.txt" || { echo "no Compiling tatic"; exit 1; }  # second run: the exe is fresh from the x5_templates build
exe=$(grep -a "Executable unittests" "$S/build_$2.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
"$exe" --ignored --nocapture "$2" > "$1" 2>&1; rc=$?
echo "z3 $2: rc=$rc, $(grep -ac '^Z3' "$1") Z3 rows" > "${RUN_DIR:?}/headline.txt"
exit $rc
