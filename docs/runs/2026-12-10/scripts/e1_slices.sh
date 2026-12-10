#!/bin/bash
# e1_slices.sh <probe exe> <cell>...: the driver's stream build alone (the sweep of salt 1, stopped after its first build
# by ALLOCPROBE_EXIT; exe built with patches/e1_probe.patch), once per cell `<threads>+<slice>` (slice: the inputs
# `value_classes` holds at a time, PROBE_SLICE; 0 is the memo it replaced), output to $RUN_DIR/<i>t<cell>.txt; under
# run.ps1, from the worktree root. Headline: each cell's build line, the build's wall (the last stream's end), its
# interner line and a checksum of its streams' candidates. A cell may repeat (a timed rotation).
set -o pipefail
. scripts/gate/arm_env.sh
exe="$(cygpath -u "$1")"; shift; rc=0; i=0
for cell in "$@"; do
  i=$((i+1)); t=${cell%%+*}; o="$RUN_DIR/${i}t$(echo "$cell" | tr '+' 's')"; mkdir -p "$o"
  mapfile -t e < <(sweep_env 1 "$(cygpath -w "$o")")
  e+=("STREAM_THREADS=$t" ALLOCPROBE_EXIT=1 "PROBE_SLICE=${cell#*+}")
  env "${e[@]}" "$exe" sweep < /dev/null > "$o.txt" 2>&1 || rc=1
  wall=$(grep '^ALLOCPROBE stream' "$o.txt" | sed -E 's/.* end ([0-9]+) ms.*/\1/' | sort -n | tail -1)
  echo "$cell: $(grep '^ALLOCPROBE build' "$o.txt"); build $wall ms; $(grep '^ALLOCPROBE interner after' "$o.txt"); candidates $(grep '^ALLOCPROBE stream' "$o.txt" | sed -E 's/.*(sum [0-9a-f]+).*(cands [0-9]+)/\1 \2/' | md5sum | cut -c1-12)" | tee -a "$RUN_DIR/headline.txt"
done
exit $rc
