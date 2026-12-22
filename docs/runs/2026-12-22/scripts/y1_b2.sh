#!/bin/bash
# y1: build the lib test exe of the y1 spike worktree, then run the b2 template survey twice (prototype, and control = both
# halves of the prototype off), writing Y1B rows (name, count, verdict, WAT hash, call_indirect count) to $OUT/y1_b2_proto.tsv
# and $OUT/y1_b2_control.tsv. cargo -j 6, own target dir (CARGO_TARGET_DIR).
OUT="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/y1"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_49b83e0c-bb6-3" || exit 1
cargo test -j 6 -p tatic --lib --no-run > "$OUT/build_b2.txt" 2>&1 || { tail -30 "$OUT/build_b2.txt"; exit 1; }
grep -aq "Compiling tatic " "$OUT/build_b2.txt" || { echo "no Compiling tatic"; exit 1; }
exe=$(grep -a "Executable unittests" "$OUT/build_b2.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
export Y1_WHICH=b2 Y1_B2="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/wf_49b83e0c-bb6-3/docs/runs/2026-12-21/b2_templates.tsv"
unset Y1_MUT
"$exe" --ignored --nocapture y1_probe 2>&1 | grep -a "^Y1B" > "$OUT/y1_b2_proto.tsv"
Y1_MUT=control "$exe" --ignored --nocapture y1_probe 2>&1 | grep -a "^Y1B" > "$OUT/y1_b2_control.tsv"
echo "y1 b2: $(wc -l < "$OUT/y1_b2_proto.tsv") proto rows, $(grep -ac Accepted "$OUT/y1_b2_proto.tsv") Accepted; control $(wc -l < "$OUT/y1_b2_control.tsv") rows, $(grep -ac Accepted "$OUT/y1_b2_control.tsv") Accepted" > "${RUN_DIR:?}/headline.txt"
cat "${RUN_DIR}/headline.txt"
