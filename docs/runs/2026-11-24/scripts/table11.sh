#!/bin/bash
# s3 (2026-11-24): do band 11's 14 always-missed laws (band11_shapes.py's law file) need a larger class table? Runs the
# held-out check on them with CHK.exe (table to size 9) and CHK11.exe (the same tree with classes.rs SIZE = 11), under
# no rules and under each loop's rules of R and the 79200 arm (2026-11-24-ladder100), and prints the misses per check. u1 (2026-11-24) ran it on
# held_13, held_15 and held_17 in one call (run 2026-11-24-u1-table11-bands).
# Usage: table11.sh <law files, comma-separated> <exe names...>   (LOOPS="1_1 2_3" picks salt_loop pairs, default all nine; ARMS as well)
IFS=, read -ra FILES <<< "$1"; shift
X="$LOCALAPPDATA/claude-runs/tatic/2026-11-23-floor4x-exes"; L="$LOCALAPPDATA/claude-runs/tatic/2026-11-24-ladder100"
E="$(mktemp -d)"; : > "$E/none.txt"
for LAWS in "${FILES[@]}"; do echo "== $LAWS"
for exe in "$@"; do
  for a in none ${ARMS:-R F79200h}; do
    for sl in ${LOOPS:-1_1 1_2 1_3 2_1 2_2 2_3 3_1 3_2 3_3}; do
      s=${sl%_*} l=${sl#*_}; src=$a side=B; [ $a = R ] && { src=S1650; side=A; }
      rules="$L/$src/s${s}_$side/cold_streams_streams_${l}_none/rules.txt"; [ $a = none ] && rules="$E/none.txt"
      out=$(env MACHINE_STATE=0 CHECK_FAST=1 CHECK_RULES="$(cygpath -w "$rules")" CHECK_LAWFILE="$(cygpath -w "$LAWS")" \
        "$X/$exe.exe" rule_set_kernel_check --ignored --nocapture < /dev/null 2>&1)
      grep -q '^CHECKED ' <<< "$out" || { echo "$exe $a $sl: no CHECKED line"; continue; }
      echo "$exe $a s${s}_l$l: $(grep -c -E '^(MACHINE|NOTPROVED) ' <<< "$out") missed"
      [ $a = none ] && break
    done
  done
done
done
rm -r "$E"
