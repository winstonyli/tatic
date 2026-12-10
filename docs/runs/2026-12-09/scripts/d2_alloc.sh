#!/bin/bash
# d2_alloc.sh <probe exe> <cell>...: the driver's stream build alone (the sweep of salt 1, stopped after its first
# build by ALLOCPROBE_EXIT; exe built with patches/d2_alloc_probe.patch), once per cell `<threads>[:<purge delay>][+<passes>]`
# (passes: the prototype's value classes in that many sweeps, ALLOCPROBE_PASSES), output to $RUN_DIR/t<cell>.txt; under
# run.ps1, from the worktree root. Headline: each cell's build line and a checksum of its streams' candidates.
set -o pipefail
. scripts/gate/arm_env.sh
exe="$(cygpath -u "$1")"; shift; rc=0
for cell in "$@"; do
  c=${cell%%+*}; t=${c%%:*}; o="$RUN_DIR/t$(echo "$cell" | tr ':+' 'pk')"; mkdir -p "$o"
  mapfile -t e < <(sweep_env 1 "$(cygpath -w "$o")")
  e+=("STREAM_THREADS=$t" ALLOCPROBE_EXIT=1); [ "$c" != "$t" ] && e+=("MIMALLOC_PURGE_DELAY=${c#*:}"); [ "$cell" != "$c" ] && e+=("ALLOCPROBE_PASSES=${cell#*+}")
  env "${e[@]}" "$exe" sweep < /dev/null > "$o.txt" 2>&1 || rc=1
  echo "$cell: $(grep '^ALLOCPROBE build' "$o.txt"); candidates $(grep '^ALLOCPROBE stream' "$o.txt" | sed -E 's/.*(sum [0-9a-f]+).*(cands [0-9]+)/\1 \2/' | md5sum | cut -c1-12)" | tee -a "$RUN_DIR/headline.txt"
done
exit $rc
