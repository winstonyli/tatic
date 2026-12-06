#!/bin/bash
# f6 (2026-12-06): w1/u1's `lt` on top recounted on main after the scoring visit cap 50, the round table and the cleanup's
# TP1 and TP3. One fresh exe, three env files: A (none, main's default), U (LT_ON_TOP=1, default extras), B (LT_ON_TOP=1
# LT_EXTRAS_N=728, w1's). Gates A against U then A against B, A reused from the first through ARM_CACHE. Counts only
# (no -Timed), JOBS=1, ARM_MB=12288. Usage: from the worktree root under run.ps1: ltrecount.sh <salts...>
# tools/runs/target/release/runs.exe must exist: in a worktree nested under the main checkout cargo takes main's root as
# the workspace, so build a copy of tools/runs outside the tree and copy runs.exe in (f6 did, source identical to main's).
# Table: python -P docs/runs/2026-12-06/scripts/ltrecount_table.py <raw run dir> < /dev/null
set -o pipefail
X="$RUN_DIR/exes"; mkdir -p "$X"; T="${CARGO_TARGET_DIR:?set CARGO_TARGET_DIR}"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
[ -x tools/runs/target/release/runs.exe ] || { echo "runs.exe missing"; exit 1; }
cargo build --release -p church-bv -j 4 > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in A U B; do cp -f "$T/release/church-bv.exe" "$X/$a.exe" || exit 1; done
: > "$X/A.exe.env"; printf 'LT_ON_TOP=1\n' > "$X/U.exe.env"; printf 'LT_ON_TOP=1\nLT_EXTRAS_N=728\n' > "$X/B.exe.env"
md5sum "$X"/*.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$base/cache")"
for c in U B; do
  mkdir -p "$base/$c"
  RUN_DIR="$base/$c" JOBS=1 ARM_MB=12288 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A.exe")" "$(cygpath -d "$X/$c.exe")" "$@" > "$base/$c.log" 2>&1 || rc=1
done
for c in U B; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}')"; grep -h '^total\|^streams_ab' "$base/$c.log"
  grep -rh 'applicable candidates' "$base/$c"/s*_B --include='mine_*.log' | sort | uniq -c | sort -rn | head -4
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "U $(tail -1 "$base/U.log"); B $(tail -1 "$base/B.log")" > "$base/headline.txt"
exit $rc
