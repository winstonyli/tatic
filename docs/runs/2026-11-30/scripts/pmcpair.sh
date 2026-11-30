#!/bin/bash
# j3 (2026-11-30): IPC per function of salt 4's W50 sweep at cap 50 before (P = afb9e4c) and after (W = 3446fd0) w1's
# table insert, to say where i1's ~2% more CPU per instruction in W goes. The sweep's six mines (loops 1-3, mines 0 and 1)
# are ~95% of its instructions (d1's loops 1-2 mines alone are 4585 of i1's 6847 G); a whole-sweep trace (~4 GB) does
# not fit the disk, so each mine is profiled alone: both exes built with icmine.patch, large pages off, debug info;
# each mine's settings from icgate.sh env (arm B); each P/W pair recorded back to back (order alternating per mine)
# under the Samply task's pmcprof mode on CPUs 0-5 with total load logged, tallied by ipc_nosym.sh, trace deleted.
# No direct rules runs: i1 found both exes' sweep rules equal to the gate's. ipc_split.py splits W - P per mine and summed.
# Usage under run.ps1: pmcpair.sh
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; S="$root/docs/runs/2026-11-29/scripts"; G="$root/.claude/worktrees"; T="$LOCALAPPDATA/cargo-targets"
icg="$root/docs/runs/2026-11-28/scripts/icgate.sh"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536" CARGO_PROFILE_RELEASE_DEBUG=true
for a in P:afb9e4c W:3446fd0; do n=${a%%:*}; c=${a#*:}; wt="$G/pp$n"
  [ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" "$c" > "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  (cd "$wt" && git checkout -q -- . && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" && git rev-parse HEAD && git diff --stat \
    && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-pp$n") >> "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  mkdir -p "$RUN_DIR/$n" && cp -f "$T/tatic-pp$n/release/church-bv.exe" "$T/tatic-pp$n/release/church_bv.pdb" "$RUN_DIR/$n/" || exit 1
done
j=0
for l in 1 2 3; do for k in 0 1; do m="l${l}m$k"; o=$(LOOP=$l bash "$icg" env 4 B $k) || exit 1; j=$((j + 1))
  [ $((j % 2)) = 1 ] && order="P W" || order="W P"
  for n in $order; do
    free=$(powershell -NoProfile -Command "[int]((Get-PSDrive C).Free/1GB)" | tr -d '\r')
    [ "$free" -ge 5 ] || { echo "$m$n: only $free GB free, stopping"; exit 1; }
    typeperf "\\Processor(_Total)\\% Processor Time" -si 5 -sc 720 -o "$(cygpath -w "$RUN_DIR/load_$m$n.csv")" -y > /dev/null 2>&1 & tp=$!
    powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/$n/church-bv.exe")" -Mode pmcprof \
      -Cpu 0,1,2,3,4,5 -Out "$(cygpath -w "$RUN_DIR/t_$m$n.etl")" -ExeArgs "mine,$(cygpath -d "$o/env.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof_$m$n.log" 2>&1 || { kill "$tp"; exit 1; }
    kill "$tp" 2>/dev/null; wait "$tp" 2>/dev/null
    ld=$(awk -F'","' 'NR > 2 { gsub(/"/, "", $2); s += $2; c++ } END { if (c) printf "load %.0f%% over %d samples", s / c, c }' "$RUN_DIR/load_$m$n.csv")
    bash "$S/ipc_nosym.sh" "$RUN_DIR/t_$m$n.etl" "$RUN_DIR/$n/church-bv.exe" > "$RUN_DIR/ipc_$m$n.tsv" || exit 1
    rm -f "$RUN_DIR/t_$m$n.etl"
    echo "$m$n: $ld; $(head -1 "$RUN_DIR/ipc_$m$n.tsv")" | tee -a "$RUN_DIR/summary.txt"
  done
done; done
# the six mines summed per arm: sample counts add, rows by function name
for n in P W; do awk -F'\t' 'FNR == 1 { split($0, h, " "); I += h[4]; C += h[6]; next } { i[$3] += $1; c[$3] += $2 }
  END { printf "pid all instr %d cycles %d ipc %.4f\n", I, C, I / C; for (x in i) printf "%d\t%d\t%s\n", i[x], c[x], x }' "$RUN_DIR"/ipc_l?m?$n.tsv > "$RUN_DIR/ipc_all$n.tsv" || exit 1; done
for m in l1m0 l1m1 l2m0 l2m1 l3m0 l3m1 all; do
  python -P "$S/ipc_split.py" "$RUN_DIR/ipc_${m}P.tsv" "$RUN_DIR/ipc_${m}W.tsv" < /dev/null > "$RUN_DIR/split_$m.txt" 2>&1 || exit 1
  echo "$m: $(head -3 "$RUN_DIR/split_$m.txt" | tr -d '\r' | tr '\n' ' ')" | tee -a "$RUN_DIR/summary.txt"
done
for n in P W; do git -C "$root" worktree remove --force "$G/pp$n" && rm -rf "${T:?}/tatic-pp$n"; done
tail -7 "$RUN_DIR/summary.txt" | tr '\n' ' ' > "$RUN_DIR/headline.txt"
