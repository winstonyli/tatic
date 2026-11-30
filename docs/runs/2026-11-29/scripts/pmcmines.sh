#!/bin/bash
# y3 (2026-11-29): IPC per function of the l3 gate's salt-4 W50 mines (loops 1 and 2, mines 0 and 1) at scoring cap 100 (A)
# and 50 (B), to say whether r1's 9% more CPU per instruction at cap 50 over salt 4's sweep is cycles per instruction in the
# sweep's own mines (u2 covered only w1's mine 0). Exe: f6b3d89 (r1's code) with icmine.patch, large pages off, debug info.
# Each mine's settings come from icgate.sh env (LOOP=1|2); each runs once directly (rules against the gate's), then under
# the Samply task's pmcprof mode on CPUs 0-5 (ipcprof.sh's recipe), its trace deleted once tallied. ipc_split.py then
# splits the change per mine and over the four mines summed. Since a1 the trace is tallied by ipc_nosym.sh (seconds, not
# y3's 15-51 min of symbolized dump; same table), and each recording logs total CPU load (typeperf, every 5 s; it includes
# the mine's own 6 CPUs, 37.5%). Usage under run.ps1: pmcmines.sh [l1m0A ...] (named mines only: no sums or splits; b3)
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; here="$root/docs/runs/2026-11-29/scripts"; wt="$root/.claude/worktrees/y3"
icg="$root/docs/runs/2026-11-28/scripts/icgate.sh"; T="$LOCALAPPDATA/cargo-targets/tatic-y3"
X="/c/Program Files (x86)/Windows Kits/10/Windows Performance Toolkit/xperf.exe"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536" CARGO_PROFILE_RELEASE_DEBUG=true
[ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" f6b3d89 > "$RUN_DIR/build.log" 2>&1 || exit 1
(cd "$wt" && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" && git rev-parse HEAD && git diff --stat \
  && cargo build --release -p church-bv -j 8 --target-dir "$T") >> "$RUN_DIR/build.log" 2>&1 || exit 1
cp -f "$T/release/church-bv.exe" "$T/release/church_bv.pdb" "$RUN_DIR/" || exit 1
for l in 1 2; do for k in 0 1; do for a in A B; do m="l${l}m$k$a"
  [ $# -gt 0 ] && [[ " $* " != *" $m "* ]] && continue
  o=$(LOOP=$l bash "$icg" env 4 $a $k) || exit 1
  "$RUN_DIR/church-bv.exe" mine "$(cygpath -w "$o/env.txt")" > "$RUN_DIR/mine_$m.log" 2>&1 || exit 1
  grep '^RULEMINER chosen' "$RUN_DIR/mine_$m.log" | cmp -s - "$o/chosen_saved.txt" && r="rules same" || r="rules DIFFER"
  typeperf "\\Processor(_Total)\\% Processor Time" -si 5 -sc 720 -o "$(cygpath -w "$RUN_DIR/load_$m.csv")" -y > /dev/null 2>&1 & tp=$!
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/church-bv.exe")" -Mode pmcprof \
    -Cpu 0,1,2,3,4,5 -Out "$(cygpath -w "$RUN_DIR/t_$m.etl")" -ExeArgs "mine,$(cygpath -d "$o/env.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof_$m.log" 2>&1 || { kill "$tp"; exit 1; }
  kill "$tp" 2>/dev/null; wait "$tp" 2>/dev/null
  ld=$(awk -F'","' 'NR > 2 { gsub(/"/, "", $2); s += $2; n++ } END { if (n) printf "load %.0f%% over %d samples", s / n, n }' "$RUN_DIR/load_$m.csv")
  bash "$here/ipc_nosym.sh" "$RUN_DIR/t_$m.etl" "$RUN_DIR/church-bv.exe" > "$RUN_DIR/ipc_$m.tsv" || exit 1
  rm -f "$RUN_DIR/t_$m.etl"
  echo "$m: $r; $ld; $(head -1 "$RUN_DIR/ipc_$m.tsv")" | tee -a "$RUN_DIR/summary.txt"
done; done; done
[ $# -gt 0 ] && { (cd "$root" && git worktree remove --force "$wt") && rm -rf "$T"; tr '\n' ' ' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"; exit 0; }
# the four mines summed per arm: sample counts add, rows by function name
for a in A B; do awk -F'\t' 'FNR == 1 { split($0, h, " "); I += h[4]; C += h[6]; next } { i[$3] += $1; c[$3] += $2 }
  END { printf "pid all instr %d cycles %d ipc %.4f\n", I, C, I / C; for (n in i) printf "%d\t%d\t%s\n", i[n], c[n], n }' "$RUN_DIR"/ipc_l?m?$a.tsv > "$RUN_DIR/ipc_all$a.tsv" || exit 1; done
for m in l1m0 l1m1 l2m0 l2m1 all; do
  python -P "$here/ipc_split.py" "$RUN_DIR/ipc_${m}A.tsv" "$RUN_DIR/ipc_${m}B.tsv" < /dev/null > "$RUN_DIR/split_$m.txt" 2>&1 || exit 1
  echo "$m: $(head -3 "$RUN_DIR/split_$m.txt" | tr -d '\r' | tr '\n' ' ')" | tee -a "$RUN_DIR/summary.txt"
done
(cd "$root" && git worktree remove --force "$wt") && rm -rf "$T" "$RUN_DIR/symcache"
tail -5 "$RUN_DIR/summary.txt" | tr '\n' ' ' > "$RUN_DIR/headline.txt"
