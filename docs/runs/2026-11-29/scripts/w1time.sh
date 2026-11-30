#!/bin/bash
# y1 (2026-11-29): job CPU and wall of the l3 gate's salt-4 W50 sweep (scoring cap 50) before and after w1's scoring table
# insert (RuleTable::plus): P = afb9e4c, W = 3446fd0, both large pages off, one arm at a time in `runs time` rounds on a
# quiet machine (as r1's timesweep.sh). Each run's loop rules are compared with the gate's B arm.
# The exes read data, corpus and source files from their build worktree's path (CARGO_MANIFEST_DIR, fixed at compile
# time), so the worktrees y1P and y1W stay until a timed run ends (e2: a run without them panicked in held_lt.rs).
# Usage: under run.ps1, w1time.sh build (exes into y1-exes, targets removed, worktrees kept); then under run.ps1 -Timed,
# w1time.sh [salt 4] [rounds 3] (worktrees removed at the end)
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; . "$root/scripts/gate/arm_env.sh"; G="$root/.claude/worktrees"; T="$LOCALAPPDATA/cargo-targets"
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-l3-scgate/W50"
X="$LOCALAPPDATA/claude-runs/tatic/y1-exes"; mkdir -p "$X"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
if [ "$1" = build ]; then
for a in P:afb9e4c W:3446fd0; do n=${a%%:*}; c=${a#*:}; wt="$G/y1$n"
  [ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" "$c" > "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  (cd "$wt" && git rev-parse HEAD && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-y1$n") >> "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  cp -f "$T/tatic-y1$n/release/church-bv.exe" "$X/$n.exe" || exit 1
  rm -rf "$T/tatic-y1$n"
done
exit 0
fi
s=${1:-4}; rounds=${2:-3}
for n in P W; do [ -d "$G/y1$n/crates/church-bv/data" ] || { echo "worktree y1$n missing: run w1time.sh build"; exit 1; }; done
d=$(cygpath -w "$RUN_DIR"); args=()
for n in P W; do
  mapfile -t e < <(sweep_env "$s" "$d\\{arm}_{r}")
  args+=(-- "$n" LT_ON_TOP=1 LT_EXTRAS_N=728 RULEMINER_SCORE_VISIT=50 "${e[@]}" "$(cygpath -w "$X/$n.exe")" sweep)
done
"$root/tools/runs/target/release/runs.exe" time "$d" --rounds "$rounds" --max-hours 4 --affinity CFF "${args[@]}" < /dev/null \
  > "$RUN_DIR/time.txt" 2>&1; rc=$?
for o in "$RUN_DIR"/[PW]_*/; do r=""
  for l in 1 2 3; do f=cold_streams_streams_${l}_none/rules.txt; cmp -s "$o/$f" "$L/s${s}_B/$f" && r="$r same" || r="$r DIFFER"; done
  echo "$(basename "$o") rules$r"
done | tee "$RUN_DIR/summary.txt"
tail -n 12 "$RUN_DIR/time.txt" | tee -a "$RUN_DIR/summary.txt"
grep -E 'jobcpu|median' "$RUN_DIR/time.txt" | tr '\n' ' ' > "$RUN_DIR/headline.txt"
for n in P W; do git -C "$root" worktree remove --force "$G/y1$n"; done
exit $rc
