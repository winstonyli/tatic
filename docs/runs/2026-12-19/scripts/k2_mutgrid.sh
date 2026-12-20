#!/bin/bash
# k2 A: mutants' accepted terms WITH the grid (wasm of the mutated module vs eval)
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k2"
export SPIKE_N=487 SPIKE_SHARDS=4
rc=0
for m in 1 2 3 4 5 6; do
  idx=$S/idx_m15.txt; [ $m = 6 ] && idx=$S/idx_m6.txt
  pids=()
  for s in 0 1 2 3; do
    SPIKE_IDX=$idx SPIKE_MUT=$m SPIKE_SHARD=$s "$S/spike.exe" --ignored --nocapture self_ref_terms_through_the_pipeline > "$S/grid${m}_$s.txt" 2>&1 &
    pids+=($!)
  done
  for p in "${pids[@]}"; do wait $p || rc=1; done
done
echo "grid done rc=$rc" > "$RUN_DIR/headline.txt"
exit $rc
