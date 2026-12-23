#!/bin/bash
# b4b: build the 16-byte-per-iteration probe on the old (4fade830) and new (b417adcc) trees, one after the other.
B="C:/Users/Winston Li/AppData/Local/Temp/claude/s/313291975619/scratchpad/b4b"
R="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees"
RD="$RUN_DIR"
bash "$B/b4_build.sh" "$R/b4b-old" old || exit 1
bash "$B/b4_build.sh" "$R/next-f" new || exit 1
rm -f "$R/b4b-old/crates/tatic/examples/b4_alloc.rs" "$R/next-f/crates/tatic/examples/b4_alloc.rs"
"$B/b4_old.exe" check 2> "$B/check_old.txt"; o=$?; "$B/b4_new.exe" check 2> "$B/check_new.txt"; n=$?
echo "b4b built both; check old rc=$o new rc=$n" > "$RD/headline.txt"
