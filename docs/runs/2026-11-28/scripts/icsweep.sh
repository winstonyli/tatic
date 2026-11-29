#!/bin/bash
# q2 (2026-11-29): icount of the l3 gate's whole W50 sweeps (salts 4-6, arms A = cap 100, B = cap 50) on CPUs 0-5, the work
# behind its job CPU (the sweep and its child mines and serves, all one exe): beside p2's loop-1 mines (-28%) and the job
# CPU (-19%), it says how much of the gap is work and how much the gate's JOBS=2 contention. One exe for both arms, main
# (same crates as 21623f5) with large pages off, copied to SA.exe and SB.exe so each arm's processes carry their own image name; each copy's .exe.env is
# w1's env (scgate.sh), RULEMINER_SCORE_VISIT and the gate's sweep recipe (arm_env.sh). Each loop's rules are compared with
# the gate's. Usage under run.ps1: icsweep.sh [salts, default 4 5 6]
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; . "$root/scripts/gate/arm_env.sh"
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-l3-scgate/W50"; I="$LOCALAPPDATA/claude-runs/tatic/j1-icmine"
# built here from the main checkout: an exe finds crates/church-bv/data by its build path, and m3's N was built in the
# icn worktree, since removed (its sweep panicked on held_lt.txt)
T="$LOCALAPPDATA/cargo-targets/tatic-q2"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
(cd "$root" && git rev-parse HEAD && cargo build --release -p church-bv -j 8 --target-dir "$T") > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in A B; do cp -f "$T/release/church-bv.exe" "$I/S$a.exe" || exit 1; done
for s in ${@:-4 5 6}; do for a in A B; do
  o="$RUN_DIR/s$s$a"; mkdir -p "$o"; [ $a = A ] && v=100 || v=50
  { printf '%s\n' LT_ON_TOP=1 LT_EXTRAS_N=728 "RULEMINER_SCORE_VISIT=$v"; sweep_env $s "$(cygpath -w "$o")"; } > "$I/S$a.exe.env"
  cp -f "$I/S$a.exe.env" "$o/exe.env"
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -d "$I/S$a.exe")" -Runs 1 -Cpu 0,1,2,3,4,5 \
    -TimeoutSec 3600 -ExeArgs sweep > "$RUN_DIR/ic_s$s$a.txt" 2>&1 || exit 1
  r=""; for l in 1 2 3; do f=cold_streams_streams_${l}_none/rules.txt; cmp -s "$o/$f" "$L/s${s}_$a/$f" && r="$r same" || r="$r DIFFER"; done
  echo "s$s$a $(awk -F'\t' '$1 ~ /^[0-9]+$/ {t+=$3; n++} END {print t, n " procs"}' "$RUN_DIR/ic_s$s$a.txt"); rules$r" | tee -a "$RUN_DIR/summary.txt"
done; done
awk '{t[substr($1,3,1)]+=$2} END {printf "A %.1f G  B %.1f G  B/A %.4f\n", t["A"]/1e9, t["B"]/1e9, t["B"]/t["A"]}' "$RUN_DIR/summary.txt" | tee -a "$RUN_DIR/summary.txt"
echo "$(tr '\n' ' ' < "$RUN_DIR/summary.txt")" > "$RUN_DIR/headline.txt"
