#!/bin/bash
# i1 (2026-11-30): retired instructions of salt 4's W50 sweep at scoring cap 50 (y1's timed workload) before and after w1's
# table insert, to say whether y1's -12.1% job CPU is fewer instructions or faster ones. P = afb9e4c, W = 3446fd0, both
# with envsub.patch (an `env <file> <subcommand>` entry: the counting task starts the exe with its own environment) and
# large pages off. One sweep per icount call on CPUs 0-5, order P W W P, each into a fresh SWEEP_OUT; a run's count is
# the sum over its processes (the sweep and its workers). Each run's loop rules are compared with the gate's B arm.
# The exes read data from their build worktrees (CARGO_MANIFEST_DIR), so those stay until the end.
# Usage under run.ps1: swcount.sh
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; here="$root/docs/runs/2026-11-30"; G="$root/.claude/worktrees"; T="$LOCALAPPDATA/cargo-targets"
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-l3-scgate/W50"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
for a in P:afb9e4c W:3446fd0; do n=${a%%:*}; c=${a#*:}; wt="$G/sc$n"
  [ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" "$c" > "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  (cd "$wt" && git checkout -q -- . && git apply "$here/patches/envsub.patch" && git rev-parse HEAD && git diff --stat \
    && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-sc$n") >> "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  cp -f "$T/tatic-sc$n/release/church-bv.exe" "$RUN_DIR/$n.exe" || exit 1
done
i=0
for n in P W W P; do i=$((i + 1)); o="$RUN_DIR/${n}_$i"; mkdir -p "$o"
  free=$(powershell -NoProfile -Command "[int]((Get-PSDrive C).Free/1GB)" | tr -d '\r')
  [ "$free" -ge 6 ] || { echo "run $i: only $free GB free, stopping"; exit 1; }
  printf '%s\n' MACHINE_STATE=0 SALT=4 "SWEEP_OUT=$(cygpath -w "$o")" LT_ON_TOP=1 LT_EXTRAS_N=728 RULEMINER_SCORE_VISIT=50 > "$o/env.txt"
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -d "$RUN_DIR/$n.exe")" -Runs 1 \
    -Cpu 0,1,2,3,4,5 -Out "$(cygpath -w "$RUN_DIR/ic_$i")" -ExeArgs "env,$(cygpath -d "$o/env.txt"),sweep" -TimeoutSec 3600 \
    > "$RUN_DIR/ic_$i.txt" 2>&1 || { cat "$RUN_DIR/ic_$i.txt"; exit 1; }
  r=""; for l in 1 2 3; do f=cold_streams_streams_${l}_none/rules.txt; cmp -s "$o/$f" "$L/s4_B/$f" && r="$r same" || r="$r DIFFER"; done
  tr -d '\r' < "$RUN_DIR/ic_$i.txt" | awk -F'\t' -v n="$n" -v i="$i" -v r="$r" '$1 ~ /^[0-9]+$/ { s += $3; p++ }
    END { printf "%s %d: %d processes, %.3f G instructions, rules%s\n", n, i, p, s / 1e9, r }' | tee -a "$RUN_DIR/summary.txt"
done
awk '{ g[$1] += $5; c[$1]++ } END { printf "P mean %.3f G, W mean %.3f G, W/P %.4f\n", g["P"] / c["P"], g["W"] / c["W"], (g["W"] / c["W"]) / (g["P"] / c["P"]) }' \
  "$RUN_DIR/summary.txt" | tee -a "$RUN_DIR/summary.txt"
for n in P W; do git -C "$root" worktree remove --force "$G/sc$n" && rm -rf "${T:?}/tatic-sc$n"; done
rm -f "$RUN_DIR/P.exe" "$RUN_DIR/W.exe"
tr '\n' ' ' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
