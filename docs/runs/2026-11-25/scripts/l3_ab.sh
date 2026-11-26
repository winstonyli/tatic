#!/bin/bash
# l3 and x2 gate (2026-11-25): one salt-1 sweep at 2 lanes per run, arms A = d0dd636 (main, before l3), B = 2d796b0 (l3:
# guarded case-tree lemmas), C = cb93428 (x2: Moore classes over reachable carries). `count`: builds the three exes at
# the sweep profile (checking out `crates` at each commit in the l3 worktree, then restoring it), then retired
# instructions A B C A B C pinned to CPU 4 (icount.ps1, ICOUNT.md); every run's laws_*.txt and m.tsv (but its serve seconds) must equal run 1's.
# `time <count run dir> [order (A C A C)]`: wall seconds per run in that order with those exes (launch under run.ps1 -Timed).
# Usage: l3_ab.sh count <l3 worktree> [cpu (4)] | l3_ab.sh time <count run dir> [order]
mode="$1"
run() { # <i> <name> <exe dir> <cmd prefix...>: one sweep into out_<i>
  local i=$1 e=$3; shift 3
  printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$RUN_DIR/out_$i")" SWEEP_LANES=2 > "$e/church-bv.exe.env"
  "$@"
}
same() { # <i>: whether run i's rules equal run 1's (m.tsv's fifth column is serve seconds, so it is cut)
  diff -rq --exclude='*.log' --exclude='*.results' --exclude='cold_streams.tsv' --exclude='m.tsv' "$RUN_DIR/out_1" "$RUN_DIR/out_$1" > /dev/null || { echo DIFFERENT; return; }
  local a
  for a in "$RUN_DIR/out_1"/*/m.tsv; do
    cmp -s <(cut -f1-4,6- "$a") <(cut -f1-4,6- "$RUN_DIR/out_$1/${a#"$RUN_DIR/out_1/"}") || { echo DIFFERENT; return; }
  done
  echo same
}
if [ "$mode" = count ]; then
  wt="$2"; cpu=${3:-4}; T="$LOCALAPPDATA/cargo-targets/tatic-lag"
  for arm in A:d0dd636 B:2d796b0 C:cb93428; do
    name=${arm%%:*}; rev=${arm#*:}
    (cd "$wt" && git checkout -q "$rev" -- crates && CARGO_TARGET_DIR="$T" cargo build --profile sweep -j 8 -p church-bv) || { (cd "$wt" && git checkout -q HEAD -- crates); exit 1; }
    mkdir -p "$RUN_DIR/exe_$name" && cp "$T/sweep/church-bv.exe" "$RUN_DIR/exe_$name/" && echo "built $name at $rev" | tee -a "$RUN_DIR/built.txt"
  done
  (cd "$wt" && git checkout -q HEAD -- crates && git status --short crates) || exit 1
  i=0
  for name in A B C A B C; do
    i=$((i + 1)); out="$RUN_DIR/${i}_$name.txt"; e="$RUN_DIR/exe_$name"
    run $i $name "$e" powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$e/church-bv.exe")" -Runs 1 -Cpu $cpu -ExeArgs sweep -Out "$(cygpath -w "$RUN_DIR/icount_$i")" < /dev/null > "$out" 2>&1
    sum=$(awk -F'\t' '$1 ~ /^[0-9]+$/ { s += $3; n++; v[n] = $3 } END { asort(v); printf "%d procs %.1f G workers %.1f G", n, s / 1e9, (v[n] + v[n-1]) / 1e9 }' "$out")
    echo "run $i $name: $sum rules $(same $i)" | tee -a "$RUN_DIR/summary.txt"
  done
  awk '{ a[$3] = a[$3] " " $6 "/" $9 } END { for (k in a) print k a[k] }' "$RUN_DIR/summary.txt" | sort | tr '\n' ';' > "$RUN_DIR/headline.txt"
  grep -q DIFFERENT "$RUN_DIR/summary.txt" && echo " rules DIFFER" >> "$RUN_DIR/headline.txt"
elif [ "$mode" = time ]; then
  src="$2"; i=0
  for name in ${3:-A C A C}; do
    i=$((i + 1)); e="$RUN_DIR/exe_$name"; mkdir -p "$e" && cp "$src/exe_$name/church-bv.exe" "$e/"
    t0=$(date +%s.%N)
    run $i $name "$e" "$e/church-bv.exe" sweep < /dev/null > "$RUN_DIR/${i}_$name.txt" 2>&1 || echo "run $i exit $?" >> "$RUN_DIR/summary.txt"
    echo "run $i $name: $(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN { printf "%.1f", b - a }') s rules $(same $i)" | tee -a "$RUN_DIR/summary.txt"
  done
  awk '{ a[$3] = a[$3] " " $4 } END { for (k in a) print k a[k] }' "$RUN_DIR/summary.txt" | sort | tr '\n' ';' > "$RUN_DIR/headline.txt"
fi
cat "$RUN_DIR/headline.txt"
