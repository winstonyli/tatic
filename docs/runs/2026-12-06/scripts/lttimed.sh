#!/bin/bash
# n3 (2026-12-06): f6's arm B (LT_ON_TOP=1 LT_EXTRAS_N=728) against A (main's default), timed: one exe, two env files,
# one arm at a time (JOBS=1), no arm cache, under run.ps1 -Timed (the CPU lease). The number read is the job CPU ratio;
# the counts repeat f6's. Usage: from the worktree root under run.ps1 -Timed: lttimed.sh <salts...>
# tools/runs/target/release/runs.exe must exist (ltrecount.sh's header says why a nested worktree cannot build it).
set -o pipefail
X="$RUN_DIR/exes"; mkdir -p "$X"; T="${CARGO_TARGET_DIR:?set CARGO_TARGET_DIR}"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
[ -x tools/runs/target/release/runs.exe ] || { echo "runs.exe missing"; exit 1; }
cargo build --release -p church-bv -j 4 > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in A B; do cp -f "$T/release/church-bv.exe" "$X/$a.exe" || exit 1; done
: > "$X/A.exe.env"; printf 'LT_ON_TOP=1\nLT_EXTRAS_N=728\n' > "$X/B.exe.env"
tools/runs/target/release/runs.exe state > "$RUN_DIR/state_before.txt" 2>&1
env -u ARM_CACHE JOBS=1 ARM_MB=12288 bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A.exe")" "$(cygpath -d "$X/B.exe")" "$@" > "$RUN_DIR/ab.log" 2>&1; rc=$?
tools/runs/target/release/runs.exe state > "$RUN_DIR/state_after.txt" 2>&1
grep -h '^salt \|^total \|^streams_ab' "$RUN_DIR/ab.log" > "$RUN_DIR/summary.txt"
grep -h '^total ' "$RUN_DIR/ab.log" | sed -E 's/; memo.*//' | tr '\n' ' ' > "$RUN_DIR/headline.txt"
exit $rc
