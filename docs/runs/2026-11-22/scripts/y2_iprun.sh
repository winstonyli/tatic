#!/bin/bash
# y2 probe run: proof-cost-split on m2's inputs (cmp3d, 100 served laws) with the inst-probe exe, once (the node-tally run 2026-11-22-instprobe-m2 ran it twice: identical)
in="$(cygpath -m "/c/Users/Winston Li/Documents/GitHub/tatic/docs/runs/2026-11-07/m2-inputs")"
exe="$LOCALAPPDATA/cargo-targets/tatic-instprobe/release/church-bv.exe"
for r in 1; do
  CHECK_FAMILY=cmp3d CHECK_RULES="$in/rules.txt" CHECK_LAWFILE="$in/laws_serve_100.txt" "$exe" proof-cost-split < /dev/null 2>&1 | grep -E "^(COST|probe_inst)" | sed "s/^/run$r /"
done
grep probe_inst "$RUN_DIR/../$(basename "$RUN_DIR")/out.log" 2>/dev/null | tail -1 > "$RUN_DIR/headline.txt"
