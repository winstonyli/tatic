#!/bin/bash
# k2 B and C: (1) the 217 both-diverge terms at default budgets with child/trap classes; (2) 40 sampled all-diverge at x10;
# (3) the 4 NotCovered terms: 8x work budget, specialisation off, both
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k2"
export SPIKE_N=487 SPIKE_MUT=0 SPIKE_SHARDS=4
shards() { # name idx
  pids=()
  for s in 0 1 2 3; do
    SPIKE_IDX=$2 SPIKE_SHARD=$s "$S/spike3.exe" --ignored --nocapture self_ref_terms_through_the_pipeline > "$S/$1_$s.txt" 2>&1 &
    pids+=($!)
  done
  for p in "${pids[@]}"; do wait $p || rc=1; done
  echo "$1: $(grep -ah '^SPIKE ' $S/$1_?.txt | wc -l) lines rc=$rc" >> "$RUN_DIR/progress.txt"
}
rc=0
shards d217 $S/idx_d217.txt
SPIKE_EVALMULT=10 SPIKE_STACKMULT=10 SPIKE_FUELMULT=10 shards b10 $S/b_idx.txt
SPIKE_BUDGETMULT=8 shards c_b8 $S/idx_nc.txt
SPIKE_NOSPEC=1 shards c_ns $S/idx_nc.txt
SPIKE_NOSPEC=1 SPIKE_BUDGETMULT=8 shards c_nsb8 $S/idx_nc.txt
cp "$RUN_DIR/progress.txt" "$RUN_DIR/headline.txt"
exit $rc
