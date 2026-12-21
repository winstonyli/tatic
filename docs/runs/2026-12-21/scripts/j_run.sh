#!/bin/bash
# j: the Decide j probes (j_ed.py's tests j1..j4) as two test exes, built in turn: arm on (today's second attempt) runs j1_sizes, j2_modules, j3_b2
# and the j4 arms once directly; arm off (second attempt removed) runs j3_b2 and j4 once directly. Both exes are kept in <scratch>/j. Edits reverted with git.
# Ran as <scratch>/j/j_run.sh (run.ps1); outputs <scratch>/j/out_<arm>.txt.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
J="$S/j"
T="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
export J_IN="$J/census_fr.tsv;$J/templates_all.tsv" J_B2="$J/templates_b2.tsv"
cd "$T" || exit 2
rc=0
for arm in on off; do
  git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
  python -P "$J/j_ed.py" "$T" docs/runs/2026-12-21/i3_applied.tsv $arm < /dev/null || { rc=1; break; }
  cargo test -p tatic -j 6 --lib --no-run > "$J/build_$arm.txt" 2>&1 || { rc=1; break; }
  grep -aq "Compiling tatic " "$J/build_$arm.txt" || { rc=1; break; }
  exe=$(grep -a "Executable unittests" "$J/build_$arm.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
  cp "$exe" "$J/j_$arm.exe" || { rc=1; break; }
  if [ $arm = on ]; then tests="j1_sizes j2_modules j3_b2 j4_arm_z j4_arm_a j4_arm_b j4_arm_c"; else tests="j3_b2 j4_arm_z j4_arm_a j4_arm_b"; fi
  : > "$J/out_$arm.txt"
  for t in $tests; do "$J/j_$arm.exe" --ignored --nocapture $t >> "$J/out_$arm.txt" 2>&1 || rc=1; done
done
git checkout -- crates/tatic/src/jit/compile.rs crates/tatic/src/gate/tests/typed_family.rs
echo "j rc=$rc; J1 rows $(grep -ac '^J1	' "$J/out_on.txt"), J2 rows $(grep -ac '^J2	' "$J/out_on.txt"), J3 rows on $(grep -ac '^J3	' "$J/out_on.txt") off $(grep -ac '^J3	' "$J/out_off.txt")" > "${RUN_DIR:?}/headline.txt"
exit $rc
