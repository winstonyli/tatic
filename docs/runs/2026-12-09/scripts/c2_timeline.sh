#!/bin/bash
# c2_timeline.sh <exes dir>: one salt of the gate, A then B (JOBS=1), with each process's commit sampled every 250 ms
# by c2_sampler.ps1 (its Windows path in SAMPLER); under run.ps1, from the worktree root. Headline: the gate's last line.
set -o pipefail
X="$(cygpath -u "$1")"; out="$(cygpath -w "$RUN_DIR/commit.tsv")"; stop="$(cygpath -w "$RUN_DIR/stop")"
powershell -NoProfile -File "$SAMPLER" "$out" "$stop" &
sp=$!
RUN_DIR="$RUN_DIR/ab" JOBS=1 ARM_MB=12288 env -u ARM_CACHE bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A.exe")" "$(cygpath -d "$X/B.exe")" 1 > "$RUN_DIR/ab.log" 2>&1; rc=$?
: > "$RUN_DIR/stop"; wait $sp
tail -1 "$RUN_DIR/ab.log" > "$RUN_DIR/headline.txt"
exit $rc
