#!/bin/bash
# k2 A mutants 1..7 over the 451 accepted terms (SPIKE_IDX), gate only (no grid), WAT written per accepted term
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k2"
export SPIKE_N=487 SPIKE_WATDIR=$S/wat SPIKE_DECLOG=1 SPIKE_SHARDS=4 SPIKE_NOGRID=1 SPIKE_IDX=$S/accepted_idx.txt
rc=0
for m in 1 2 3 4 5 6 7; do
  pids=()
  for s in 0 1 2 3; do
    SPIKE_MUT=$m SPIKE_SHARD=$s "$S/spike.exe" --ignored --nocapture self_ref_terms_through_the_pipeline > "$S/mut${m}_$s.txt" 2>&1 &
    pids+=($!)
  done
  for p in "${pids[@]}"; do wait $p || rc=1; done
  echo "mut $m: $(grep -ah '^SPIKE ' $S/mut${m}_?.txt | wc -l) lines" >> "$RUN_DIR/headline.txt"
done
tail -1 "$RUN_DIR/headline.txt" > "$RUN_DIR/h2.txt"; mv "$RUN_DIR/h2.txt" "$RUN_DIR/headline.txt"
exit $rc
