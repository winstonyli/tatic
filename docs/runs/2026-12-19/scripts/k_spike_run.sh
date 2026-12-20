#!/bin/bash
# k1 spike: the ignored test of the spike patch (docs/superpowers/spikes/2026-12-19-k1-self-ref-spike.patch) in the
# spike tree, its output to a scratch file named by SPIKE_TAG; the run log keeps only the last 80 lines.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-spike-k"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/spike-k"
cargo test -p tatic -j 6 --lib -- --ignored --nocapture self_ref_terms_through_the_pipeline > "C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k1/out_$SPIKE_TAG.txt" 2>&1
grep -a "SPIKE\|STAGE\|test result\|panicked\|error" "C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/k1/out_$SPIKE_TAG.txt" | tail -80
