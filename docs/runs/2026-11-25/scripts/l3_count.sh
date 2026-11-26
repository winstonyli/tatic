#!/bin/bash
# s1 step 1 (2026-11-25): how much of tree_proof's case trees a reachable-carry guard would prune. One salt-1 sweep of
# church-bv at ac607e9 with docs/runs/2026-11-25/patches/l3-probe.patch (L3PROBE line per side per tree_proof call; L3MEASURE unset);
# lemmas deduped on (encoding hash, machine key, inputs), weighted by (m + 1) case-tree nodes. Usage: l3_count.sh <exe>
exe="$1"; mkdir -p "$RUN_DIR/exe" && cp "$exe" "$RUN_DIR/exe/church-bv.exe" || exit 1
L3PROBE=1 MACHINE_STATE=0 SALT=1 SWEEP_OUT="$(cygpath -w "$RUN_DIR/out")" "$RUN_DIR/exe/church-bv.exe" sweep > "$RUN_DIR/sweep.txt" 2>&1 || exit 1
grep -rh '^L3PROBE' "$RUN_DIR/out" "$RUN_DIR/sweep.txt" | tr -d '\r' | sort -u -t$'\t' -k2,2 -k6,6 -k12 > "$RUN_DIR/l3.txt"
awk -F'\t' '{ g = ($3 > 0) ? "lagged" : "unlagged"; w = $11 + 1; n[g]++; full[g] += w * $10; pr[g] += w * $9
  if ($8 < 2 ^ $7) part[g]++ }
  END { for (g in n) printf "%s: %d side-lemma sets (%d with unreachable carries), pruned/full nodes %.3f (%d / %d)\n", g, n[g], part[g], pr[g] / full[g], pr[g], full[g] }' "$RUN_DIR/l3.txt" | sort | tee "$RUN_DIR/summary.txt"
tr '\n' ';' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
