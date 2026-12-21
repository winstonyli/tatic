#!/bin/bash
# v3, v4: the variants of t4's 46 `Width` terms (v3_variants.py's list, <scratch>/v3/list.tsv) through the t4 spike exe
# (<scratch>/t4/spike.exe, run 2026-12-20-t4-build) with the wrap on, 4 shards, output to <scratch>/v3/arm_<shard>.txt.
# Usage (through run.ps1): bash v3_run.sh
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
export SPIKE_R3LIST="$S/v3/list.tsv" SPIKE_SHARDS=4 SPIKE_WRAP=1
rc=0; pids=()
for s in 0 1 2 3; do
  SPIKE_SHARD=$s "$S/t4/spike.exe" --ignored --nocapture r3_entry_wrap_terms > "$S/v3/arm_$s.txt" 2>&1 &
  pids+=($!)
done
for p in "${pids[@]}"; do wait $p || rc=1; done
echo "v3: $(grep -ah '^SPIKE ' "$S"/v3/arm_?.txt | wc -l) lines" > "${RUN_DIR:?}/headline.txt"
exit $rc
