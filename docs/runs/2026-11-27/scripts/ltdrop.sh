#!/bin/bash
# m1 (2026-11-27): do j1's C1 rules lose the control because the lt rules displace lt-free ones? Scores C1's rules
# held-only three ways with C0.exe (ltminer 806d44a): K, C1's rules as they are (must give C1's held 2952); D, C1's rules
# without every rule naming `lt`; and A, A's rules (must give 2476). Usage: from the ltminer worktree root under run.ps1: ltdrop.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop/C1"
base="$RUN_DIR"; src="$base/src"; rc=0
for s in "$@"; do
  cp -r "$J/s${s}_A" "$src/s${s}_A" 2>/dev/null || { mkdir -p "$src"; cp -r "$J/s${s}_A" "$src/s${s}_A"; } || exit 1
  cp -r "$J/s${s}_B" "$src/s${s}_K" && cp -r "$J/s${s}_B" "$src/s${s}_D" || exit 1
  for l in 1 2 3; do f="$src/s${s}_D/cold_streams_streams_${l}_none/rules.txt"; grep -v 'lt(' "$f" > "$f.tmp" && mv "$f.tmp" "$f" || exit 1; done
done
for arm in K D A; do
  RUN_DIR="$base/$arm" bash scripts/gate/streams_ab.sh --held-only "$(cygpath -d "$X/C0.exe")" "$(cygpath -w "$src")" $arm "$@" > "$base/$arm.log" 2>&1 || rc=1
done
for arm in K D A; do echo "$arm: $(grep -h '^salt' "$base/$arm.log" | tr '\n' ' ')"; done > "$base/summary.txt"
for s in "$@"; do for l in 1 2 3; do echo "rules s$s l$l: K $(grep -c . "$src/s${s}_K/cold_streams_streams_${l}_none/rules.txt") D $(grep -c . "$src/s${s}_D/cold_streams_streams_${l}_none/rules.txt")"; done; done >> "$base/summary.txt"
tr '\n' ';' < <(head -3 "$base/summary.txt") > "$base/headline.txt"
exit $rc
