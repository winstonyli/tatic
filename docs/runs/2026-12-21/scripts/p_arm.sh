#!/bin/bash
# The p resurvey: the pinned typed family on main (arm 0), with the k1 own-name spike (1), with the a2 patch (2) and
# with its entry wrap on (3), each dumping one outcome a term. Usage (as %TEMP%/pk1/arm.sh, through run.ps1): arm.sh <arm>
ARM=$1
P="$TEMP/pk1"
WT="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/spike-pk1"
cd "$WT" || exit 9
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-spike-pk1"
git reset -q --hard 06883f17 && git clean -fdq crates || exit 9
case $ARM in
 1) git apply "$P/k1-on-main.patch" || exit 9 ;;
 2) git apply "$P/a2.patch" || exit 9 ;;
 3) git apply "$P/a2.patch" || exit 9; export SPIKE_WRAP=1 ;;
esac
git apply "$P/dump.patch" || exit 9
OUT="$P/arm$ARM"; mkdir -p "$OUT"
: > "$OUT/log.txt"
if [ "$ARM" != 0 ]; then
  cargo test -p tatic -j 4 --lib jit > "$OUT/jit.txt" 2>&1; echo "jit exit $?" >> "$OUT/log.txt"
  grep "^test result" "$OUT/jit.txt" >> "$OUT/log.txt"
else
  cargo test -p tatic -j 4 --lib jit > "$OUT/jit.txt" 2>&1; echo "jit exit $?" >> "$OUT/log.txt"
  grep "^test result" "$OUT/jit.txt" >> "$OUT/log.txt"
fi
UPDATE_GOLDEN=1 TF_DUMP="$OUT/dump.tsv" cargo test -p tatic -j 4 --lib the_typed_family_is_answered_as_pinned -- --ignored > "$OUT/family.txt" 2>&1
echo "family exit $?" >> "$OUT/log.txt"
cp crates/tatic/tests/golden/typed_family.txt "$OUT/golden.txt"
git checkout -q -- crates/tatic/tests/golden
H="arm$ARM: $(tr '\n' ' ' < "$OUT/log.txt")"
echo "$H" > "$RUN_DIR/headline.txt"
echo "$H"
