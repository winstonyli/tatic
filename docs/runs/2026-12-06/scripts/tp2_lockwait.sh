#!/bin/bash
# tp2_lockwait.sh (2026-12-07, y1: time waited on the class table's memo lock): builds the worktree it is run in (with the counter of
# docs/superpowers/spikes/2026-12-07-lock-wait-counter.patch applied) and runs one cold sweep at salt 1, then sums the workers' LOCKWAIT lines.
# Usage: tp2_lockwait.sh (inside run.ps1 -Kind probe, from the spike worktree)
bash "$(dirname "$0")/../../2026-12-03/scripts/tp_build.sh" || exit 1
T="$LOCALAPPDATA/cargo-targets/tatic-tp/sweep"; out="$RUN_DIR/out"
export MACHINE_STATE=0 SALT=1 SWEEP_OUT="$(cygpath -w "$out")"
TIMEFORMAT='sweep real %R s, cpu %U+%S s'; time "$T/church-bv.exe" sweep > "$RUN_DIR/sweep.log" 2>&1 || exit 1
grep -rah '^LOCKWAIT' "$out" | sed -E 's/[a-z_]+=//g' | awk '{l+=$2; c+=$3; w+=$4; n++} END{printf "LOCKWAIT %d lines: locks %d, contended %d (%.2f%%), waited %.2f s\n", n, l, c, 100*c/l, w/1e9}' | tee "$RUN_DIR/headline.txt"
