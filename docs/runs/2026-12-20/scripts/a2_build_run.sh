#!/bin/bash
# a2: build the t4 spike on x1 (worktree spike-x1) into its own target dir (the shared one judged it fresh from another
# worktree's build and compiled nothing), then run v3's 164 variants through it, wrap on, 4 shards. Ran as <scratch>/z1/build2.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-a23"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/spike-x1" || exit 2
touch crates/tatic/src/lib.rs
cargo test -p tatic -j 6 --lib --no-run > "$S/z1/build_spike.txt" 2>&1 || { grep -a -A14 '^error' "$S/z1/build_spike.txt" | head -150 > "$S/z1/builderr_spike.txt"; echo "build spike failed, see builderr_spike.txt" > "${RUN_DIR:?}/headline.txt"; exit 1; }
grep -aq "Compiling tatic " "$S/z1/build_spike.txt" || { echo "spike not recompiled" > "$RUN_DIR/headline.txt"; exit 1; }
exe=$(grep -a "Executable unittests" "$S/z1/build_spike.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
cp "$exe" "$S/z1/spike.exe" || exit 1
rc=0; pids=()
export SPIKE_R3LIST="$S/v3/list.tsv" SPIKE_SHARDS=4 SPIKE_WRAP=1
for s in 0 1 2 3; do
  SPIKE_SHARD=$s "$S/z1/spike.exe" --ignored --nocapture r3_entry_wrap_terms > "$S/z1/spk_$s.txt" 2>&1 &
  pids+=($!)
done
for p in "${pids[@]}"; do wait $p || rc=1; done
echo "a2: $(grep -ah '^SPIKE ' "$S"/z1/spk_?.txt | wc -l) lines, rc=$rc" > "$RUN_DIR/headline.txt"
exit $rc
