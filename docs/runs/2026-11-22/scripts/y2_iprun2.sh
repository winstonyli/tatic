#!/bin/bash
# y2 probe run 2: proof-cost-split on the ltf gate's salt-1 loop-3 mined rules against held laws of size 13 (the node-tally run 2026-11-22-instprobe-held also ran 15)
exe="$LOCALAPPDATA/cargo-targets/tatic-instprobe/release/church-bv.exe"
R="$(cygpath -m "$LOCALAPPDATA/claude-runs/tatic/2026-11-22-ltf-gate/s1_A/cold_streams_streams_3_none/rules.txt")"
for h in 13; do
  CHECK_RULES="$R" CHECK_LAWFILE="$(cygpath -m "/c/Users/Winston Li/Documents/GitHub/tatic/crates/church-bv/data/held_$h.txt")" "$exe" proof-cost-split < /dev/null 2>&1 | grep -E "^(COST|probe_inst)|panic|error" | sed "s/^/held$h /"
done
