#!/bin/bash
# m1 (2026-12-06): the law key (twin_key) with commutative children sorted at every node, counted. A is main's exe (the
# old key), A2 a copy of it, B this tree's. First A against A2 with no arm cache, so both run (the A/A), then A against B.
# Reused by o1 (run 2026-12-06-o1-held-lt-gates): A the old held_lt.txt baked in, B the redrawn one.
# Counts only (no -Timed), JOBS=2. Usage: from the worktree root under run.ps1: m1gates.sh <dir of A.exe A2.exe B.exe> <salts...>
set -o pipefail
X="$(cygpath -u "$1")"; shift
[ -x tools/runs/target/release/runs.exe ] || { echo "runs.exe missing"; exit 1; }
(git rev-parse HEAD && git diff --stat && md5sum "$X"/*.exe) > "$RUN_DIR/main.txt"
base="$RUN_DIR"; rc=0
for g in "aa A A2" "ab A B"; do set -- $g "${@:1}"; n=$1; a=$2; b=$3; shift 3
  mkdir -p "$base/$n"
  RUN_DIR="$base/$n" JOBS=2 ARM_MB=12288 env -u ARM_CACHE bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$a.exe")" "$(cygpath -d "$X/$b.exe")" "$@" > "$base/$n.log" 2>&1 || rc=1
done
for n in aa ab; do echo "== $n"; grep -h '^salt \|^total \|^streams_ab' "$base/$n.log"; tail -1 "$base/$n.log"
  echo "held_lt A $(cat "$base/$n"/s*_A/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}') B $(cat "$base/$n"/s*_B/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}')"; done > "$base/summary.txt"
echo "aa: $(tail -1 "$base/aa.log"); ab: $(tail -1 "$base/ab.log")" > "$base/headline.txt"
exit $rc
