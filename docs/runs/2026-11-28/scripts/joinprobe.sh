#!/bin/bash
# b1/c1 (2026-11-28): the join-search probe on w1's mine 0 (MW1 s1 cold loop 1, 243 rules), the joinprobe worktree's exe
# (docs/runs/2026-11-28/patches/joinprobe.patch). P0: no probe, its chosen rules must equal the saved mine_0.log's. P16
# (PROBE_EVERY=16): every 16th scoring rescored on the main thread from an empty memo (arm 0) and from the last evaluation's
# memo cut to what the candidate cannot touch (arm 1); counts zero-gain scorings. Usage: under run.ps1 from the worktree.
set -o pipefail
W="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-w1w2-ltextras/MW1/s1_B/cold_streams_streams_1_none"
EXE="$LOCALAPPDATA/cargo-targets/tatic-joinprobe/release/church-bv.exe"
cp -f "$EXE" "$RUN_DIR/probe.exe" || exit 1
grep '^RULEMINER chosen' "$W/mine_0.log" > "$RUN_DIR/chosen_saved.txt"
: > "$RUN_DIR/base.txt"; cp -f "$W/laws_mine_0.txt" "$RUN_DIR/laws.txt"
rc=0
for arm in P0 P16; do
  mkdir -p "$RUN_DIR/lemmas_$arm"
  env LT_ON_TOP=1 RULEMINER_FAST=1 RULEMINER_SHUFFLE=1 MIMALLOC_ALLOW_LARGE_OS_PAGES=0 RULEMINER_PHASE=1 MACHINE_BANNER=0 \
    LEMMA_CACHE="$(cygpath -w "$RUN_DIR/lemmas_$arm/lemmas.bin")" RULEMINER_THREADS=6 RULEMINER_BASE="$(cygpath -w "$RUN_DIR/base.txt")" \
    JOIN_VISIT=100 RULEMINER_LAWFILE="$(cygpath -w "$RUN_DIR/laws.txt")" PROBE_EVERY="${arm#P}" \
    "$RUN_DIR/probe.exe" mine > "$RUN_DIR/$arm.log" 2>&1 || rc=1
  grep '^RULEMINER chosen' "$RUN_DIR/$arm.log" > "$RUN_DIR/chosen_$arm.txt"
  cmp -s "$RUN_DIR/chosen_saved.txt" "$RUN_DIR/chosen_$arm.txt" && echo "$arm rules same" || echo "$arm rules DIFFER"
  grep -h 'RULEMINER join:\|^PROBE' "$RUN_DIR/$arm.log"
done > "$RUN_DIR/summary.txt"
echo "$(grep rules "$RUN_DIR/summary.txt" | tr '\n' ' ')$(grep 'PROBE zero-gain' "$RUN_DIR/summary.txt" | head -1)" > "$RUN_DIR/headline.txt"
exit $rc
