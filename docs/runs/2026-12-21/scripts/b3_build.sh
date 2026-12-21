#!/bin/bash
# b3: two test exes of the z1 tree, the second attempt of compile_expanded on and off (ed.py's switch), each run once
# directly for its counts. Exes to <scratch>/b3/b3on.exe and b3off.exe. Ran as <scratch>/b3/build.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/b3"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cd "$T" || exit 2
rc=0
for arm in on off; do
  git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
  python -P "$S/ed.py" "$T" $arm < /dev/null || { rc=1; break; }
  cargo test -p tatic -j 6 --lib --no-run > "$S/build_$arm.txt" 2>&1 || { rc=1; break; }
  exe=$(grep -a "Executable unittests" "$S/build_$arm.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
  cp "$exe" "$S/b3$arm.exe" || { rc=1; break; }
  "$S/b3$arm.exe" --ignored --nocapture b3_family_compile > "$S/direct_$arm.txt" 2>&1 || rc=1
done
git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
echo "b3 build rc=$rc; on: $(grep -a '^B3' "$S/direct_on.txt"); off: $(grep -a '^B3' "$S/direct_off.txt")" > "${RUN_DIR:?}/headline.txt"
exit $rc
