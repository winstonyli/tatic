#!/bin/bash
# g4: retired instructions of the typed family's 1918 terms through the compile pipeline alone (b3_ed.py's test
# b3_family_compile), with e3's skip (arm skip) and without it (arm z1, g4_ed.py): two test exes built in turn, each
# run once directly, then 3 runs a batch in the order skip, z1, skip, z1 (icount.ps1, CPU 4). Edits reverted with git.
# Ran as <scratch>/g4/run.sh (run.ps1); <scratch>/b3/ed.py is b3_ed.py and <scratch>/g4/ed.py is g4_ed.py.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cd "$T" || exit 2
rc=0
for arm in skip z1; do
  git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
  python -P "$S/b3/ed.py" "$T" on < /dev/null && python -P "$S/g4/ed.py" "$T" $arm < /dev/null || { rc=1; break; }
  cargo test -p tatic -j 6 --lib --no-run > "$S/g4/build_$arm.txt" 2>&1 || { rc=1; break; }
  grep -aq "Compiling tatic " "$S/g4/build_$arm.txt" || { rc=1; break; }
  exe=$(grep -a "Executable unittests" "$S/g4/build_$arm.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
  cp "$exe" "$S/g4/g4$arm.exe" || { rc=1; break; }
  "$S/g4/g4$arm.exe" --ignored --nocapture b3_family_compile > "$S/g4/direct_$arm.txt" 2>&1 || rc=1
done
git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
if [ $rc = 0 ]; then for r in 1 2; do for arm in skip z1; do
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$S/g4/g4$arm.exe")" -Runs 3 -Cpu 4 -ExeArgs --ignored,b3_family_compile > "$S/g4/count_${arm}_$r.txt" 2>&1 || rc=1
done; done; fi
echo "g4 rc=$rc; skip: $(grep -a '^B3' "$S/g4/direct_skip.txt"); z1: $(grep -a '^B3' "$S/g4/direct_z1.txt"); $(for f in "$S"/g4/count_*.txt; do echo -n "$(basename $f .txt) $(grep -a 'best' "$f" | tail -1) | "; done)" > "${RUN_DIR:?}/headline.txt"
exit $rc
