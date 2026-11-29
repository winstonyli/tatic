#!/bin/bash
# j1 (2026-11-28): w1's mine 0 (MW1 s1 cold loop 1) as one process per arm, for an icount A/B of Rules::plus. Arms: C = main
# (f126bf5, the icctl worktree), P = overlay; both with docs/runs/2026-11-28/patches/icmine.patch (a `mine` subcommand reading
# its settings from a K=V file) and large pages off at build (they can't be turned off from main, .cargo/config.toml).
# Usage under run.ps1: icmine.sh build (build both, run each once: rules against the saved mine_0.log, wall) | count <arm order, e.g. CPPC>
# ARMS="<letter>:<worktree> ..." picks other arms (default "C:icctl P:overlay"); m3 (2026-11-28): ARMS="C:icctl N:icn", N = main at
# 21623f5 (scoring cap 50), C reused from j1-icmine (cap 100). In count mode the letters name exes in j1-icmine.
set -o pipefail
G="$HOME/Documents/GitHub/tatic/.claude/worktrees"; T="$LOCALAPPDATA/cargo-targets"
W="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-w1w2-ltextras/MW1/s1_B/cold_streams_streams_1_none"
I="$LOCALAPPDATA/claude-runs/tatic/j1-icmine"; mkdir -p "$I"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
if [ "$1" = build ]; then
  for a in ${ARMS:-C:icctl P:overlay}; do
    n=${a%%:*}; d=${a#*:}
    (cd "$G/$d" && git rev-parse HEAD && git diff --stat && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-ic$n") > "$RUN_DIR/build_$n.log" 2>&1 || exit 1
    cp -f "$T/tatic-ic$n/release/church-bv.exe" "$I/$n.exe" || exit 1
  done
  grep '^RULEMINER chosen' "$W/mine_0.log" > "$I/chosen_saved.txt"; : > "$I/base.txt"; cp -f "$W/laws_mine_0.txt" "$I/laws.txt"
  printf '%s\n' LT_ON_TOP=1 RULEMINER_FAST=1 RULEMINER_SHUFFLE=1 RULEMINER_PHASE=1 MACHINE_BANNER=0 RULEMINER_THREADS=6 JOIN_VISIT=100 \
    "RULEMINER_BASE=$(cygpath -w "$I/base.txt")" "RULEMINER_LAWFILE=$(cygpath -w "$I/laws.txt")" > "$I/env.txt"
  for a in ${ARMS:-C:icctl P:overlay}; do n=${a%%:*}
    s=$(date +%s.%N); "$I/$n.exe" mine "$(cygpath -w "$I/env.txt")" > "$RUN_DIR/mine_$n.log" 2>&1 || exit 1; e=$(date +%s.%N)
    grep '^RULEMINER chosen' "$RUN_DIR/mine_$n.log" | cmp -s - "$I/chosen_saved.txt" && r="rules same" || r="rules DIFFER"
    echo "$n: $r; wall $(awk "BEGIN{print $e - $s}") s" | tee -a "$RUN_DIR/summary.txt"
  done
  echo "$(tr '\n' ' ' < "$RUN_DIR/summary.txt")" > "$RUN_DIR/headline.txt"
fi
if [ "$1" = prof ]; then # prof [<earlier prof run dir>]: rebuild both with debug info, samply each once (an arm the earlier
  # run already traced is reused), name the frames (prof_named.py); samply slows the mine about 10x, hence the hour
  export CARGO_PROFILE_RELEASE_DEBUG=true
  for a in ${ARMS:-C:icctl P:overlay}; do
    n=${a%%:*}; d=${a#*:}; mkdir -p "$RUN_DIR/$n"
    if [ -n "$2" ] && [ -f "$2/$n/pcs.json.gz" ]; then cp -f "$2/$n/"* "$RUN_DIR/$n/" || exit 1
    else
    (cd "$G/$d" && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-ic$n") > "$RUN_DIR/build_$n.log" 2>&1 || exit 1
    cp -f "$T/tatic-ic$n/release/church-bv.exe" "$T/tatic-ic$n/release/church_bv.pdb" "$RUN_DIR/$n/" || exit 1
    powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/$n/church-bv.exe")" \
      -Out "$(cygpath -w "$RUN_DIR/$n/pcs.json.gz")" -ExeArgs "mine,$(cygpath -d "$I/env.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof_$n.log" 2>&1 || exit 1
    fi
    python -P "$HOME/Documents/GitHub/tatic/docs/runs/2026-10-18/scripts/prof_named.py" "$RUN_DIR/$n" "$RUN_DIR/$n/church-bv.exe" < /dev/null > "$RUN_DIR/named_$n.log" 2>&1 || exit 1
  done
  echo "$(tr '\n' ' ' < "$RUN_DIR/summary.txt") profiled ${ARMS:-C P}" > "$RUN_DIR/headline.txt"
fi
if [ "$1" = count ]; then # count <arm order, e.g. CPPC>: RUNS (default 1) icount runs per letter on CPUS (default 4; p1, 2026-11-28:
  # a list such as 0,1,2,3,4,5 runs the mine's 6 threads on 6 cores), its trace deleted once counted
  for n in $(echo "$2" | grep -o .); do
    powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -d "$I/$n.exe")" -Runs "${RUNS:-1}" -Cpu "${CPUS:-4}" \
      -ExeArgs "mine,$(cygpath -d "$I/env.txt")" > "$RUN_DIR/ic_$n.$(date +%H%M%S).txt" 2>&1 || exit 1
    echo "$n $(awk -F'\t' '$1 ~ /^[0-9]+$/ {print $3}' "$(ls -t "$RUN_DIR"/ic_$n.*.txt | head -1)")" | tee -a "$RUN_DIR/summary.txt"
  done
  echo "$(tr '\n' ' ' < "$RUN_DIR/summary.txt")" > "$RUN_DIR/headline.txt"
fi
