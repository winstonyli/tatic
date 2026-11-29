#!/bin/bash
# r1 (2026-11-29): job CPU and wall of the l3 gate's W50 sweep alone (one arm at a time, `runs time` rounds on a quiet
# machine), arms A = cap 100, B = cap 50, on q2's exe (main, large pages off; docs/runs/2026-11-28/scripts/icsweep.sh). Beside
# q2's counts it splits the gate's 18% higher CPU per instruction at cap 50 into the JOBS=2 contention (gone here) and
# IPC (stays). Each run's loop rules are compared with the gate's. Usage under run.ps1 -Timed: timesweep.sh [salt 4] [rounds 3]
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; . "$root/scripts/gate/arm_env.sh"
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-l3-scgate/W50"; T="$LOCALAPPDATA/cargo-targets/tatic-r1"
s=${1:-4}; rounds=${2:-3}
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
(cd "$root" && git rev-parse HEAD && cargo build --release -p church-bv -j 8 --target-dir "$T") > "$RUN_DIR/build.log" 2>&1 || exit 1
exe=$(cygpath -w "$RUN_DIR/sweep.exe"); cp -f "$T/release/church-bv.exe" "$RUN_DIR/sweep.exe" || exit 1
d=$(cygpath -w "$RUN_DIR"); args=()
for a in A B; do [ $a = A ] && v=100 || v=50
  mapfile -t e < <(sweep_env "$s" "$d\\{arm}_{r}")
  args+=(-- "$a" LT_ON_TOP=1 LT_EXTRAS_N=728 "RULEMINER_SCORE_VISIT=$v" "${e[@]}" "$exe" sweep)
done
"$root/tools/runs/target/release/runs.exe" time "$d" --rounds "$rounds" --max-hours 4 --affinity CFF "${args[@]}" < /dev/null \
  > "$RUN_DIR/time.txt" 2>&1; rc=$?
for o in "$RUN_DIR"/[AB]_*/; do a=$(basename "$o"); a=${a%%_*}; r=""
  for l in 1 2 3; do f=cold_streams_streams_${l}_none/rules.txt; cmp -s "$o/$f" "$L/s${s}_$a/$f" && r="$r same" || r="$r DIFFER"; done
  echo "$(basename "$o") rules$r"
done | tee "$RUN_DIR/summary.txt"
tail -n 12 "$RUN_DIR/time.txt" | tee -a "$RUN_DIR/summary.txt"
grep -E 'jobcpu|median' "$RUN_DIR/time.txt" | tr '\n' ' ' > "$RUN_DIR/headline.txt"
exit $rc
