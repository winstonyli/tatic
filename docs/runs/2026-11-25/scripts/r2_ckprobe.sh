#!/bin/bash
# r2 (2026-11-25): the kernel work and time of each case-tree lemma's build and check, by lagged (Pair lag > 0) or not,
# over one salt-1 sweep (default lanes) of church-bv at cd9a9d8 with docs/runs/2026-11-25/patches/r2-ckprobe.patch, which
# prints a CKPROBE line per lemma built (lemma_cache hits build nothing). Usage: r2_ckprobe.sh <exe> (inside run.ps1)
exe="$1"; mkdir -p "$RUN_DIR/exe" && cp "$exe" "$RUN_DIR/exe/church-bv.exe" || exit 1
MACHINE_STATE=0 SALT=1 SWEEP_OUT="$(cygpath -w "$RUN_DIR/out")" "$RUN_DIR/exe/church-bv.exe" sweep > "$RUN_DIR/sweep.txt" 2>&1 || exit 1
grep -rh '^CKPROBE' "$RUN_DIR/out" "$RUN_DIR/sweep.txt" > "$RUN_DIR/ck.txt"
awk '{ split($2, a, "="); g = (a[2] > 0) ? "lagged" : "unlagged"; for (i = 5; i <= 8; i++) { split($i, b, "="); s[g, i] += b[2] } n[g]++ }
  END { for (g in n) printf "%s: %d lemmas, build work %d us %d, check work %d us %d\n", g, n[g], s[g,5], s[g,6], s[g,7], s[g,8] }' "$RUN_DIR/ck.txt" | sort | tee "$RUN_DIR/summary.txt"
tr '\n' ';' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
