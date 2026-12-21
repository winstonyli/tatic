#!/bin/bash
# i3: the typed family's 1918 terms as written and wrapped in the source to the least count each is typed at, with
# z1's second attempt (arm on) and without it (arm off, i3_ed.py): two test exes built in turn, the ignored test
# i3_applied run once each. Edits reverted with git. Output <scratch>/i3/out_<arm>.txt.
# Ran as <scratch>/i3/run.sh (run.ps1); <scratch>/i3/ed.py is i3_ed.py.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cd "$T" || exit 2
rc=0
for arm in on off; do
  git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
  python -P "$S/i3/ed.py" "$T" $arm < /dev/null || { rc=1; break; }
  cargo test -p tatic -j 6 --lib --no-run > "$S/i3/build_$arm.txt" 2>&1 || { rc=1; break; }
  grep -aq "Compiling tatic " "$S/i3/build_$arm.txt" || { rc=1; break; }
  exe=$(grep -a "Executable unittests" "$S/i3/build_$arm.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
  "$exe" --ignored --nocapture i3_applied > "$S/i3/out_$arm.txt" 2>&1 || rc=1
done
git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
echo "i3 rc=$rc; rows on $(grep -ac '^I3' "$S/i3/out_on.txt"), off $(grep -ac '^I3' "$S/i3/out_off.txt"); wrapped Accepted on $(grep -a '^I3' "$S/i3/out_on.txt" | cut -f7 | grep -c '^Accepted'), off $(grep -a '^I3' "$S/i3/out_off.txt" | cut -f7 | grep -c '^Accepted'); written Accepted on $(grep -a '^I3' "$S/i3/out_on.txt" | cut -f6 | grep -c '^Accepted'), off $(grep -a '^I3' "$S/i3/out_off.txt" | cut -f6 | grep -c '^Accepted')" > "${RUN_DIR:?}/headline.txt"
exit $rc
