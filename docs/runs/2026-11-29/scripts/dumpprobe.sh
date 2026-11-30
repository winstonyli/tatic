#!/bin/bash
# a1 (2026-11-29): where a pmcprof trace's text dump spends its time (y3: 15-51 min of a mine's 20-55). Records y3's
# smallest mine (loop 1, mine 1, cap 50) once at 4e6, keeps the trace, then times: the dump without symbols (event counts
# by type, the exe's sample and image lines kept), and y3's symbolized dump into ipc_tally.awk (the baseline table).
# Usage under run.ps1: dumpprobe.sh [dump | filter <dir>] (dump: reuse the kept trace, skip build and record; filter: dump the
# trace kept in <dir> with only the providers the tally reads, and check its table equals the unfiltered one)
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; here="$root/docs/runs/2026-11-29/scripts"; wt="$root/.claude/worktrees/a1"
icg="$root/docs/runs/2026-11-28/scripts/icgate.sh"; T="$LOCALAPPDATA/cargo-targets/tatic-a1"
X="/c/Program Files (x86)/Windows Kits/10/Windows Performance Toolkit/xperf.exe"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536" CARGO_PROFILE_RELEASE_DEBUG=true
if [ "$1" = filter ]; then # the kept trace in $2 through ipc_nosym.sh (filtered unsymbolized dump), against both earlier tables
  cd "$2" || exit 1; s=$(date +%s)
  bash "$here/ipc_nosym.sh" t.etl church-bv.exe > ipc_filt.tsv || exit 1
  echo "ipc_nosym.sh $(( $(date +%s) - s )) s" | tee "$RUN_DIR/summary.txt"
  { cmp -s ipc_filt.tsv ipc_nosym.tsv && cmp -s <(tail -n +2 ipc_filt.tsv) <(tail -n +2 ipc_base.tsv) && echo "table same as the full dumps" || echo "table DIFFERS"; } | tee -a "$RUN_DIR/summary.txt"
  tr '\n' ' ' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"; exit 0
fi
if [ "$1" != dump ]; then
  [ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" f6b3d89 > "$RUN_DIR/build.log" 2>&1 || exit 1
  (cd "$wt" && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" && git rev-parse HEAD \
    && cargo build --release -p church-bv -j 8 --target-dir "$T") >> "$RUN_DIR/build.log" 2>&1 || exit 1
  cp -f "$T/release/church-bv.exe" "$T/release/church_bv.pdb" "$RUN_DIR/" || exit 1
  (cd "$root" && git worktree remove --force "$wt") && rm -rf "$T"
  o=$(LOOP=1 bash "$icg" env 4 B 1) || exit 1
  s=$(date +%s)
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/church-bv.exe")" -Mode pmcprof \
    -Cpu 0,1,2,3,4,5 -Out "$(cygpath -w "$RUN_DIR/t.etl")" -ExeArgs "mine,$(cygpath -d "$o/env.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof.log" 2>&1 || exit 1
  echo "record $(( $(date +%s) - s )) s, trace $(du -m "$RUN_DIR/t.etl" | cut -f1) MB" | tee -a "$RUN_DIR/summary.txt"
fi
cd "$RUN_DIR" || exit 1
# field names of the first lines of each event type (symbolized, a few MB only)
_NT_SYMBOL_PATH="$(cygpath -w "$RUN_DIR")" _NT_SYMCACHE_PATH="$(cygpath -w "$RUN_DIR/symcache")" "$X" -tle -tti -i t.etl -symbols -a dumper -add_fieldnames 2>/dev/null \
  | awk -F, '{e=$1; gsub(/ /,"",e)} !(e in n) || n[e] < 3 {n[e]++; print} NR > 400000 {exit}' > fields.txt
s=$(date +%s)
"$X" -tle -tti -i t.etl -a dumper 2>/dev/null | awk -F, '{e=$1; gsub(/ /,"",e); c[e]++}
  $3 ~ /church-bv\.exe/ && (e == "PmcInterrupt" || e ~ /Image|DCStart/) {print > "exe_nosym.txt"}
  END {for (e in c) printf "%d\t%s\n", c[e], e | "sort -nr > events.txt"}' || exit 1
echo "nosym dump $(( $(date +%s) - s )) s" | tee -a summary.txt
s=$(date +%s)
_NT_SYMBOL_PATH="$(cygpath -w "$RUN_DIR")" _NT_SYMCACHE_PATH="$(cygpath -w "$RUN_DIR/symcache")" "$X" -tle -tti -i t.etl -symbols -a dumper 2>/dev/null \
  | awk -f "$here/ipc_tally.awk" > ipc_base.tsv || exit 1
echo "sym dump $(( $(date +%s) - s )) s; $(head -1 ipc_base.tsv)" | tee -a summary.txt
tr '\n' ' ' < summary.txt > headline.txt
