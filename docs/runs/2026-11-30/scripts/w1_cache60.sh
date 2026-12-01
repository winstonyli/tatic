# w1: rule-set-kernel-check on 60 held_15 laws without a lemma cache, then writing one, then loading it (postulate path)
D="$LOCALAPPDATA/s1-exe"; W=$(cygpath -w "$D"); C="$RUN_DIR/lemmas.bin"; rm -f "${C:?}"
export CHECK_LAWFILE="$W\laws60.txt"
for arm in none write load; do
  echo "ARM $arm"
  if [ $arm = none ]; then "$D/w1.exe" rule-set-kernel-check; else LEMMA_CACHE="$(cygpath -w "$C")" "$D/w1.exe" rule-set-kernel-check; fi 2>&1 | grep -E "CHECKED|COST|panick|error" | head -5
  ls -la "$C" 2>/dev/null | awk '{print "cache bytes", $5}'
done
