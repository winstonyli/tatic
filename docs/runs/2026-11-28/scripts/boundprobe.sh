#!/bin/bash
# e1 (2026-11-28): the tighter-bound replay on w1's mine 0 (MW1 s1 cold loop 1, 243 rules), the boundprobe worktree's exe
# (docs/runs/2026-11-28/patches/boundprobe.patch). Each round prints BPROBE: how many candidates have today's bound, the
# tightened one (no size term for stragglers touched by joins only) and a no-size ceiling at or above the winner's gain, and
# any scored candidate whose gain exceeds the tightened bound. The chosen rules must equal the saved mine_0.log's.
set -o pipefail
W="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-w1w2-ltextras/MW1/s1_B/cold_streams_streams_1_none"
EXE="$LOCALAPPDATA/cargo-targets/tatic-boundprobe/release/church-bv.exe"
cp -f "$EXE" "$RUN_DIR/probe.exe" || exit 1
grep '^RULEMINER chosen' "$W/mine_0.log" > "$RUN_DIR/chosen_saved.txt"
: > "$RUN_DIR/base.txt"; cp -f "$W/laws_mine_0.txt" "$RUN_DIR/laws.txt"; mkdir -p "$RUN_DIR/lemmas"
env LT_ON_TOP=1 RULEMINER_FAST=1 RULEMINER_SHUFFLE=1 MIMALLOC_ALLOW_LARGE_OS_PAGES=0 RULEMINER_PHASE=1 MACHINE_BANNER=0 \
  LEMMA_CACHE="$(cygpath -w "$RUN_DIR/lemmas/lemmas.bin")" RULEMINER_THREADS=6 RULEMINER_BASE="$(cygpath -w "$RUN_DIR/base.txt")" \
  JOIN_VISIT=100 RULEMINER_LAWFILE="$(cygpath -w "$RUN_DIR/laws.txt")" \
  "$RUN_DIR/probe.exe" mine > "$RUN_DIR/mine.log" 2>&1; rc=$?
grep '^RULEMINER chosen' "$RUN_DIR/mine.log" > "$RUN_DIR/chosen.txt"
cmp -s "$RUN_DIR/chosen_saved.txt" "$RUN_DIR/chosen.txt" && s="rules same" || s="rules DIFFER"
awk -v s="$s" '/^BPROBE/{for(i=2;i<=NF;i++){split($i,kv,"=");if(kv[1]!="F"&&kv[1]!="maxdiff")t[kv[1]]+=kv[2]}; if($0!~/viol=0 /)bad++; r++}
  END{printf "%s; rounds %d; scored %d laws %d; nB %d nT %d n0 %d; lB %d lT %d l0 %d; viol %d rounds %d\n",s,r,t["scored"],t["laws"],t["nB"],t["nT"],t["n0"],t["lB"],t["lT"],t["l0"],t["viol"],bad}' "$RUN_DIR/mine.log" > "$RUN_DIR/headline.txt"
cat "$RUN_DIR/headline.txt"; exit $rc
