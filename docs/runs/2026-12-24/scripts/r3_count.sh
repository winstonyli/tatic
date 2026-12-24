#!/bin/bash
# r3: retired instructions of the two timing exes of p3 at the timed size (K=5 applies in a process), at d = 10 and 20 million, 3 runs each, arms alternating (CPU 4, icount.ps1). Arm names as built: old = 254d0428 (with the allocator's change), new = 4fade830. Output $RUN_DIR/r3.txt.
B="C:/Users/Winston Li/AppData/Local/claude-runs/tatic/2026-12-24-o2-build"
OUT="${RUN_DIR:?}/r3.txt"; : > "$OUT"
for d in 10000000 20000000; do for arm in old new old new; do
  echo "== $arm d=$d" >> "$OUT"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$B/c3_$arm.exe" -Runs 3 -Cpu 4 -ExeArgs "$d,5" 2>&1 | grep -aE "^[0-9]|best|median|rror" >> "$OUT"
done; done
echo "r3: $(grep -c '^==' "$OUT") batches, $(grep -ci 'best' "$OUT") summaries" > "$RUN_DIR/headline.txt"
