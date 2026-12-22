#!/bin/bash
# x5: builds the lib test exe of the current worktree HEAD (with the x5_probe.diff test block applied) into target dir $1 and runs
# the ignored probe x5_templates over templates_b2.tsv (the 86 rows of docs/runs/2026-12-21/b2_templates.tsv: name, source),
# writing X5 rows to $2. Usage: bash x5_run.sh <target-dir-name> <out-file>; run through run.ps1.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/x5"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_25b5c454-13f-3"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/$1"
export X5_IN="$S/templates_b2.tsv"
cd "$T" || exit 2
cargo test -p tatic -j 6 --lib --no-run > "$S/build_$1.txt" 2>&1 || { tail -30 "$S/build_$1.txt"; exit 1; }
grep -aq "Compiling tatic " "$S/build_$1.txt" || { echo "no Compiling tatic"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/build_$1.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
"$exe" --ignored --nocapture x5_templates > "$2" 2>&1 || exit 1
echo "x5 $1: $(grep -ac '^X5	' "$2") rows, $(grep -a '^X5	' "$2" | grep -ac 'Accepted') Accepted" > "${RUN_DIR:?}/headline.txt"
