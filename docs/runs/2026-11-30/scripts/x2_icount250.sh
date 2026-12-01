# x2: Free arm (a) against Free arm without persisting lemma proofs (c), 250 held_15 laws, rotated A C C A
D="$LOCALAPPDATA/s1-exe"; W=$(cygpath -w "$D")
for arm in a c c a; do
  echo "BATCH $arm"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$W\s1$arm.exe" -ExeArgs proof-cost-split -Runs 3 -Cpu 4 2>&1 | grep -E 'instructions|^[0-9]|best|median|n ' 
done
