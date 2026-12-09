#!/usr/bin/env bash
# build_counts.sh <exes dir> <name>...: retired instructions of one pinned class-table build (the church-bv lib test
# `classes::tests::the_full_table_is_pinned`) for each test exe <exes dir>/<name>.exe, 5 runs each on CPU 4 through
# ~/.claude/samply/icount.ps1. Prints one line per exe and writes the medians to $RUN_DIR/headline.txt.
set -euo pipefail
dir=$1
shift
out=${RUN_DIR:-.}
: > "$out/counts.txt"
for e in "$@"; do
  line=$(powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$dir/$e.exe" -Runs 5 -Cpu 4 \
    -ExeArgs "classes::tests::the_full_table_is_pinned,--exact" | tail -1)
  echo "$e $line" | tee -a "$out/counts.txt"
done
awk '{ printf "%s%s median %s", (NR > 1 ? "; " : ""), $1, $7 } END { print "" }' "$out/counts.txt" > "$out/headline.txt"
