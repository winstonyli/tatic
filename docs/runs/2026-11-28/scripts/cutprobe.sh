#!/bin/bash
# g1 (2026-11-28): the early-cut probe on w1's mine 0 (MW1 s1 cold loop 1, 243 rules), the cutprobe worktree's exe
# (docs/runs/2026-11-28/patches/cutprobe.patch). CUTPROBE cap lines: per scoring worker or not and per visit cap, the terms
# searches would reach at that cap (a prefix of the cap-100 search) and how many would still meet. CUTPROBE abort: the
# floor abort simulated on every scored candidate (1a as-bound potentials, 1b sizes first), join terms after the abort
# point. Counts only; the chosen rules must equal the saved mine_0.log's. Usage: under run.ps1.
set -o pipefail
W="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-w1w2-ltextras/MW1/s1_B/cold_streams_streams_1_none"
EXE="$LOCALAPPDATA/cargo-targets/tatic-cutprobe/release/church-bv.exe"
cp -f "$EXE" "$RUN_DIR/probe.exe" || exit 1
grep '^RULEMINER chosen' "$W/mine_0.log" > "$RUN_DIR/chosen_saved.txt"
: > "$RUN_DIR/base.txt"; cp -f "$W/laws_mine_0.txt" "$RUN_DIR/laws.txt"; mkdir -p "$RUN_DIR/lemmas"
env LT_ON_TOP=1 RULEMINER_FAST=1 RULEMINER_SHUFFLE=1 MIMALLOC_ALLOW_LARGE_OS_PAGES=0 RULEMINER_PHASE=1 MACHINE_BANNER=0 \
  LEMMA_CACHE="$(cygpath -w "$RUN_DIR/lemmas/lemmas.bin")" RULEMINER_THREADS=6 RULEMINER_BASE="$(cygpath -w "$RUN_DIR/base.txt")" \
  JOIN_VISIT=100 RULEMINER_LAWFILE="$(cygpath -w "$RUN_DIR/laws.txt")" \
  "$RUN_DIR/probe.exe" mine > "$RUN_DIR/mine.log" 2>&1; rc=$?
grep '^RULEMINER chosen' "$RUN_DIR/mine.log" > "$RUN_DIR/chosen.txt"
cmp -s "$RUN_DIR/chosen_saved.txt" "$RUN_DIR/chosen.txt" && s="rules same" || s="rules DIFFER"
{ echo "$s"; grep -h '^CUTPROBE\|RULEMINER join:' "$RUN_DIR/mine.log"; } > "$RUN_DIR/summary.txt"
echo "$s; $(grep 'CUTPROBE abort' "$RUN_DIR/mine.log")" > "$RUN_DIR/headline.txt"
cat "$RUN_DIR/summary.txt"; exit $rc
