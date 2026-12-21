#!/bin/bash
# a2: v3's 164 variants (<scratch>/v3/list.tsv) through the t4 spike built on x1 (<scratch>/z1/spike.exe), wrap on, 4 shards.
# a3: the census (docs/runs/2026-12-11/census-fr.tsv, 1806 rows) replayed by the exes before x1 (base), at x1 and at z1,
# through the pipeline, and by base and x1 as written. Output in <scratch>/z1. z1.exe is the test exe
# of run 2026-12-20-z1-suite-family-record, copied. Ran as <scratch>/z1/arms.sh (through run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
rc=0; pids=()
export SPIKE_R3LIST="$S/v3/list.tsv" SPIKE_SHARDS=4 SPIKE_WRAP=1
for s in 0 1 2 3; do
  SPIKE_SHARD=$s "$S/z1/spike.exe" --ignored --nocapture r3_entry_wrap_terms > "$S/z1/spk_$s.txt" 2>&1 &
  pids+=($!)
done
for p in "${pids[@]}"; do wait $p || rc=1; done
pids=()
export TATIC_REPLAY_IN='C:\Users\Winston Li\Documents\GitHub\tatic\.claude\worktrees\next-f\docs\runs\2026-12-11\census-fr.tsv'
for arm in base:1 x1:1 z1:1 base:0 x1:0; do
  exe=${arm%%:*}; pl=${arm##*:}
  ( [ "$pl" = 1 ] && export TATIC_REPLAY_PIPELINE=1; TATIC_REPLAY_OUT="$S/z1/replay_${exe}_$pl.tsv" "$S/z1/$exe.exe" --ignored --nocapture census_replay > "$S/z1/replay_${exe}_$pl.log" 2>&1 ) &
  pids+=($!)
done
for p in "${pids[@]}"; do wait $p || rc=1; done
echo "a2: $(grep -ah '^SPIKE ' "$S"/z1/spk_?.txt | wc -l) lines; a3: $(cat "$S"/z1/replay_*_?.tsv | wc -l) rows in 5 files, rc=$rc" > "${RUN_DIR:?}/headline.txt"
exit $rc
