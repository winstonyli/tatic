#!/bin/bash
# k2 A baseline: all 487 terms, unmutated, with grid, 4 shards; writes WAT per accepted term, DECLINE logs
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k2"
export SPIKE_N=487 SPIKE_MUT=0 SPIKE_WATDIR=$S/wat SPIKE_DECLOG=1 SPIKE_SHARDS=4
pids=()
for s in 0 1 2 3; do
  SPIKE_SHARD=$s "$S/spike.exe" --ignored --nocapture self_ref_terms_through_the_pipeline > "$S/base_$s.txt" 2>&1 &
  pids+=($!)
done
rc=0
for p in "${pids[@]}"; do wait $p || rc=1; done
n=$(grep -ah "^SPIKE " "$S"/base_?.txt | wc -l)
echo "base: $n SPIKE lines, rc=$rc" > "$RUN_DIR/headline.txt"
exit $rc
