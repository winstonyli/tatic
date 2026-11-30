#!/bin/bash
# l2 (2026-11-30): who calls the memory copies (vcruntime140.dll) whose IPC fell in every j3 mine under w1's table insert.
# Records salt 4's loop-2 mine 1 (j3's l2m1, the smallest) on W = 3446fd0 with icmine.patch, large pages off, debug info,
# under the Samply task's pmcprof mode on CPUs 0-5 (stacks walked at each sample); keeps the trace and the exe+PDB for
# callers.sh, which names each vcruntime sample's nearest church-bv frames. Usage under run.ps1: memmove.sh [P]
# (P: afb9e4c instead, the before arm).
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; G="$root/.claude/worktrees"; T="$LOCALAPPDATA/cargo-targets"
n=${1:-W}; [ "$n" = P ] && c=afb9e4c || c=3446fd0; wt="$G/mm$n"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536" CARGO_PROFILE_RELEASE_DEBUG=true
[ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" "$c" > "$RUN_DIR/build.log" 2>&1 || exit 1
(cd "$wt" && git checkout -q -- . && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" && git rev-parse HEAD && git diff --stat \
  && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-mm$n") >> "$RUN_DIR/build.log" 2>&1 || exit 1
cp -f "$T/tatic-mm$n/release/church-bv.exe" "$T/tatic-mm$n/release/church_bv.pdb" "$RUN_DIR/" || exit 1
o=$(LOOP=2 bash "$root/docs/runs/2026-11-28/scripts/icgate.sh" env 4 B 1) || exit 1
powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/church-bv.exe")" -Mode pmcprof \
  -Cpu 0,1,2,3,4,5 -Out "$(cygpath -w "$RUN_DIR/t.etl")" -ExeArgs "mine,$(cygpath -d "$o/env.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof.log" 2>&1 || exit 1
git -C "$root" worktree remove --force "$wt" && rm -rf "${T:?}/tatic-mm$n"
ls -la "$RUN_DIR/t.etl" | tee "$RUN_DIR/headline.txt"
