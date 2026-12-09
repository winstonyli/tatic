#!/bin/bash
# staged gate, cross half (2026-12-08; plan docs/superpowers/plans/2026-12-08-staged-class-table.md, Task 4): each arm's
# rules from the gate run's ab dir scored on A's held files, from A's tree, each arm under its own exe (--held-only).
# Usage under run.ps1: staged_cross.sh <A tree> <gate run dir> <dir of A.exe B.exe>; writes $RUN_DIR/{A,B}/s<salt>_P.
set -o pipefail
asrc="$(cygpath -u "$1")"; gate="$(cygpath -u "$2")"; X="$(cygpath -u "$3")"; base="$RUN_DIR"; rc=0
[ -x "$asrc/tools/runs/target/release/runs.exe" ] || { echo "runs.exe missing in $asrc"; exit 1; }
for arm in A B; do
  mkdir -p "$base/$arm"
  RUN_DIR="$base/$arm" ARM_MB=12288 bash "$asrc/scripts/gate/streams_ab.sh" --held-only "$(cygpath -d "$X/$arm.exe")" "$gate/ab" $arm 1 2 3 > "$base/$arm.log" 2>&1 || rc=1
done
echo "cross: A $(tail -1 "$base/A.log"); B $(tail -1 "$base/B.log")" > "$base/headline.txt"
exit $rc
