# z1: rule-set-kernel-check on 250 held_15 laws, before (old) and after (new) prove_rule tries Refl first, rotated old new new old
# (the exe's worker child has the same image name, so each run shows two rows: the driver's small count and the worker's)
D="$LOCALAPPDATA/z1-exe"; W=$(cygpath -w "$D")
for arm in old new new old; do
  echo "BATCH $arm"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$W\z1$arm.exe" -ExeArgs rule-set-kernel-check -Runs 3 -Cpu 4 2>&1 | grep -E 'instructions|^[0-9]|best|median|n '
done
