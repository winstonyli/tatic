#!/bin/bash
# m1 (2026-11-25): retired-instruction counts, A B A B, of one salt-1 sweep at 2 lanes pinned to CPU 4 (icount.ps1,
# ICOUNT.md): A at 5bdbe67 (n1, before m1), B at 2fc61ca (m1: StepProof builds each table's lambda once). Builds both at
# the sweep profile in the lag worktree (A by checking out m1's two files at 5bdbe67, then restoring them).
# Usage: m1_ab.sh <lag worktree> [cpu (4)]
lag="$1"; cpu=${2:-4}; T="$LOCALAPPDATA/cargo-targets/tatic-lag"
build() { # <name>
  (cd "$lag" && CARGO_TARGET_DIR="$T" cargo build --profile sweep -j 8 -p church-bv && mkdir -p "$RUN_DIR/exe_$1" &&
    cp "$T/sweep/church-bv.exe" "$RUN_DIR/exe_$1/" && echo "built $1 at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)" | tee -a "$RUN_DIR/built.txt")
}
files="crates/church-bv/src/machine.rs crates/tatic-wasm/src/encoding/tables.rs"
build B || exit 1
(cd "$lag" && git checkout 5bdbe67 -- $files) || exit 1
build A; rc=$?
(cd "$lag" && git checkout HEAD -- $files) || exit 1
[ $rc = 0 ] || exit 1
i=0
for name in A B A B; do
  i=$((i + 1)); out="$RUN_DIR/${i}_$name.txt"; e="$RUN_DIR/exe_$name"
  printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$RUN_DIR/out_$i")" SWEEP_LANES=2 > "$e/church-bv.exe.env"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$e/church-bv.exe")" -Runs 1 -Cpu $cpu -ExeArgs sweep -Out "$(cygpath -w "$RUN_DIR/icount_$i")" < /dev/null > "$out" 2>&1
  # all processes, then the largest two (the workers)
  sum=$(awk -F'\t' '$1 ~ /^[0-9]+$/ { s += $3; n++; v[n] = $3 } END { asort(v); printf "%d procs %.1f G workers %.1f G", n, s / 1e9, (v[n] + v[n-1]) / 1e9 }' "$out")
  echo "run $i $name: $sum" | tee -a "$RUN_DIR/summary.txt"
done
awk '{ a[$3] = a[$3] " " $6 "/" $9 } END { for (k in a) print k a[k] }' "$RUN_DIR/summary.txt" | sort | tr '\n' ';' | tee "$RUN_DIR/headline.txt"
