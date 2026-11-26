#!/bin/bash
# s1 steps 2-3 (2026-11-25): kernel work to build and check guarded case-tree lemmas against unguarded ones, for every
# (encoding, side machine) with unreachable carries, over one salt-1 sweep of church-bv at ac607e9 with
# docs/runs/2026-11-25/patches/l3-probe.patch. An L3M line per arm (each in a fresh thread, cold caches): U unguarded,
# H hypothesis guard, M mux guard, P / Q preservation (hypothesis / mux). Usage: l3_measure.sh <exe> (inside run.ps1)
exe="$1"; mkdir -p "$RUN_DIR/exe" && cp "$exe" "$RUN_DIR/exe/church-bv.exe" || exit 1
L3PROBE=1 L3MEASURE=1 MACHINE_STATE=0 SALT=1 SWEEP_OUT="$(cygpath -w "$RUN_DIR/out")" "$RUN_DIR/exe/church-bv.exe" sweep > "$RUN_DIR/sweep.txt" 2>&1 || exit 1
grep -rh '^L3M' "$RUN_DIR/out" "$RUN_DIR/sweep.txt" | tr -d '\r' | sort -u -t$'\t' -k2,2 -k4,4 -k6,6 > "$RUN_DIR/l3m.txt"
awk -F'\t' '{ a = substr($6, 1, 1); g = ($3 > 0) ? "lagged" : "unlagged"; if ($11 != "ok") bad[g, a]++; b[g, a] += $7; c[g, a] += $9; n[g]++ }
  END { for (g in n) printf "%s: build/check work U %d/%d H %d/%d M %d/%d P %d/%d Q %d/%d; failed H %d M %d P %d Q %d\n", g, b[g,"U"], c[g,"U"], b[g,"H"], c[g,"H"], b[g,"M"], c[g,"M"], b[g,"P"], c[g,"P"], b[g,"Q"], c[g,"Q"], bad[g,"H"], bad[g,"M"], bad[g,"P"], bad[g,"Q"] }' "$RUN_DIR/l3m.txt" | sort | tee "$RUN_DIR/summary.txt"
tr '\n' ';' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
