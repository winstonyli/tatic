#!/bin/bash
# u2 (2026-11-29): IPC per function of w1's mine 0 at scoring cap 100 (A) and 50 (B), to say which functions r1's 9% higher
# CPU per instruction at cap 50 comes from. One exe for both arms: main (HEAD) with icmine.patch, large pages off, debug
# info; A's settings file is j1's plus RULEMINER_SCORE_VISIT=100. Each arm runs once directly (its rules against j1's saved
# cap-100 mine and m3's cap-50 one), then once under the Samply task's pmcprof mode on CPUs 0-5 (a stack every 4e6
# instructions and every 4e6 cycles); ipc_tally.awk counts each function's leaf samples of both kinds, and the trace is
# deleted. Then ipc_split.py splits the change in cycles per instruction into mix and per-function rate.
# Usage under run.ps1: ipcprof.sh
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; here="$root/docs/runs/2026-11-29/scripts"; wt="$root/.claude/worktrees/ipc"
I="$LOCALAPPDATA/claude-runs/tatic/j1-icmine"; M3="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-m3-icmine"; T="$LOCALAPPDATA/cargo-targets/tatic-ipc"
X="/c/Program Files (x86)/Windows Kits/10/Windows Performance Toolkit/xperf.exe"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536" CARGO_PROFILE_RELEASE_DEBUG=true
[ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" HEAD > "$RUN_DIR/build.log" 2>&1 || exit 1
(cd "$wt" && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" && git rev-parse HEAD && git diff --stat \
  && cargo build --release -p church-bv -j 8 --target-dir "$T") >> "$RUN_DIR/build.log" 2>&1 || exit 1
cp -f "$T/release/church-bv.exe" "$T/release/church_bv.pdb" "$RUN_DIR/" || exit 1
cp -f "$I/env.txt" "$RUN_DIR/env_B.txt"; { cat "$I/env.txt"; echo RULEMINER_SCORE_VISIT=100; } > "$RUN_DIR/env_A.txt"
grep '^RULEMINER chosen' "$M3/mine_N.log" > "$RUN_DIR/chosen_m3_N.txt"
for a in A B; do [ $a = A ] && want="$I/chosen_saved.txt" || want="$RUN_DIR/chosen_m3_N.txt"
  "$RUN_DIR/church-bv.exe" mine "$(cygpath -w "$RUN_DIR/env_$a.txt")" > "$RUN_DIR/mine_$a.log" 2>&1 || exit 1
  grep '^RULEMINER chosen' "$RUN_DIR/mine_$a.log" | cmp -s - "$want" && r="rules same" || r="rules DIFFER"
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/church-bv.exe")" -Mode pmcprof \
    -Cpu 0,1,2,3,4,5 -Out "$(cygpath -w "$RUN_DIR/t_$a.etl")" -ExeArgs "mine,$(cygpath -d "$RUN_DIR/env_$a.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof_$a.log" 2>&1 || exit 1
  (cd "$RUN_DIR" && _NT_SYMBOL_PATH="$(cygpath -w "$RUN_DIR")" _NT_SYMCACHE_PATH="$(cygpath -w "$RUN_DIR/symcache")" "$X" -tle -tti -i "t_$a.etl" -symbols -a dumper 2>/dev/null) \
    | awk -f "$here/ipc_tally.awk" > "$RUN_DIR/ipc_$a.tsv" || exit 1
  rm -f "$RUN_DIR/t_$a.etl"
  echo "$a: $r; $(head -1 "$RUN_DIR/ipc_$a.tsv")" | tee -a "$RUN_DIR/summary.txt"
done
python -P "$here/ipc_split.py" "$RUN_DIR/ipc_A.tsv" "$RUN_DIR/ipc_B.tsv" < /dev/null > "$RUN_DIR/split.txt" 2>&1 || exit 1
cat "$RUN_DIR/split.txt" >> "$RUN_DIR/summary.txt"
(cd "$root" && git worktree remove --force "$wt") && rm -rf "$T" "$RUN_DIR/symcache"
echo "$(head -3 "$RUN_DIR/summary.txt" | tr '\n' ' ')" > "$RUN_DIR/headline.txt"
