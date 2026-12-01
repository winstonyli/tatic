# q1: retired instructions of the 250-law held-out kernel check at TREE_BITS 14 (q14) and 16 (q16), rotated A B B A, 2 runs a batch
D="$LOCALAPPDATA/q1-exe"; W=$(cygpath -w "$D")
for arm in 14 16 16 14; do
  echo "BATCH $arm"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$W\q$arm.exe" -ExeArgs rule-set-kernel-check -Runs 2 -Cpu 0,1,2,3,4,5 -TimeoutSec 1800 2>&1 | grep -E 'instructions|^[0-9]|best|median|n '
done
