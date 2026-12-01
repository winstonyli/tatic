# s1 spike: rotated icount batches A B B A over the two LEMMA_TABLE arms of proof-cost-split (250 held_15 laws (v3))
D="$LOCALAPPDATA/s1-exe"; W=$(cygpath -w "$D")
for arm in a b b a; do
  echo "BATCH $arm"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$W\s1$arm.exe" -ExeArgs proof-cost-split -Runs 3 -Cpu 4 2>&1 | grep -E 'instructions|^[0-9]|best|median|n ' 
done
