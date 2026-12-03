#!/usr/bin/env bash
# tp_tables.sh (2026-12-03, cleanup throughput survey TP): writes the saved tables of the cold-sweep profile (run 2026-12-03-tp-prof).
# Usage: bash docs/runs/2026-12-03/scripts/tp_tables.sh > docs/runs/2026-12-03/tp-profile.txt
R="$LOCALAPPDATA/claude-runs/tatic/2026-12-03-tp-prof/C"
Q() { python -P docs/runs/2026-12-03/scripts/tp_query.py "$R" "$@" < /dev/null; }
echo "== run 2026-12-03-tp-prof, commit 6e5157e-dirty, one cold sweep, profile shares only (no timing claim); busy samples:"; Q stage
echo; echo "== WORK lines (walk match op), summed per output folder"
for d in 1 2 3; do cat "$R"/out/cold_streams_streams_${d}_none/*.log | grep -h '^WORK' | sed -E 's/WORK walk=([0-9]+) match=([0-9]+) op=([0-9]+)/\1 \2 \3/' | awk -v d=$d '{w+=$1;m+=$2;o+=$3;n++} END{print "streams_"d"_none: "n" lines, WORK walk="w" match="m" op="o}'; done
echo; Q top 40
echo; echo "== stage inclusive shares"
Q incl 'stream_laws' 'Prover::prove' 'Scorer::score_laws' 'rewrite_plan' 'rewrite_memo' 'prove_eq' 'join_or_machine' 'join_eq' 'join_search' 'join_walk' 'Classes::normalize' 'Classes::replacement' 'ValueMemo::fill' 'ValueMemo::agree' 'shuffled' 'machine_fallback' 'tree_proof' 'shared_lemma' 'Lemmas::prove' 'check_in' 'whnf_in' 'def_eq_in' 'Mutex::lock' 'mi_' 'term_gb'
echo; echo "== exclusive partition (first matching stage wins)"
Q part 'stream_laws' 'Prover::prove' 'join_walk' 'join_search' 'join_eq' 'prove_eq' 'rewrite_uncached' 'Scorer::score_laws' 'Job::with_rules'
echo; echo "== per process"; Q proc 'stream_laws' 'Prover::prove' 'Scorer::score_laws'
echo; echo "== utilisation (30 s bins)"; Q util 30
