#!/bin/bash
# r3: the 268 entry-own-name terms (docs/runs/2026-12-20/r3_terms.tsv) through the spike exe (built by r3_build.sh) in
# three arms: a wrap off, b SPIKE_WRAP=1, c SPIKE_WRAP=1 SPIKE_MUT=1; 4 shards each, output to <scratch>/arm_<a|b|c>_<shard>.txt.
# Usage (through run.ps1): bash r3_run.sh [arms, default "a b c"]
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/r3"
export SPIKE_R3LIST="C:/Users/WINSTO~1/Documents/GitHub/tatic/.claude/worktrees/next-f/docs/runs/2026-12-20/r3_terms.tsv"
export SPIKE_SHARDS=4
rc=0
: > "${RUN_DIR:?}/headline.txt"
for arm in ${1:-a b c}; do
  pids=()
  for s in 0 1 2 3; do
    case $arm in
      a) ;;
      b) export SPIKE_WRAP=1 ;;
      c) export SPIKE_WRAP=1 SPIKE_MUT=1 ;;
    esac
    SPIKE_SHARD=$s "$S/spike.exe" --ignored --nocapture r3_entry_wrap_terms > "$S/arm_${arm}_$s.txt" 2>&1 &
    pids+=($!)
  done
  for p in "${pids[@]}"; do wait $p || rc=1; done
  unset SPIKE_WRAP SPIKE_MUT
  echo "arm $arm: $(grep -ah '^SPIKE ' "$S"/arm_${arm}_?.txt | wc -l) lines" >> "$RUN_DIR/headline.txt"
done
tail -3 "$RUN_DIR/headline.txt" | tr '\n' ' ' > "$RUN_DIR/h2.txt"; mv "$RUN_DIR/h2.txt" "$RUN_DIR/headline.txt"
exit $rc
