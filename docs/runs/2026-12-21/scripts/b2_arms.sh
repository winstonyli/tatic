#!/bin/bash
# b2: the 1079 h2 and 3312 m1 templates (<scratch>/b2/templates_h.tsv: dumped by b2_extract.py, hashed by b2_hashes.py) replayed
# through the pipeline (census_replay) by the test exes before x1 (382112ef), at x1 (03e8a6c6) and at z1 (the exe of run
# 2026-12-20-z1-suite-family-record), in <scratch>/z1. Output <scratch>/b2/tpl_<exe>.tsv. Ran as <scratch>/b2/arms.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
rc=0; pids=()
export TATIC_REPLAY_IN="$(cygpath -w "$S/b2/templates_h.tsv")" TATIC_REPLAY_PIPELINE=1
for exe in base x1 z1; do
  TATIC_REPLAY_OUT="$(cygpath -w "$S/b2/tpl_$exe.tsv")" "$S/z1/$exe.exe" --ignored --nocapture census_replay > "$S/b2/tpl_$exe.log" 2>&1 &
  pids+=($!)
done
for p in "${pids[@]}"; do wait $p || rc=1; done
echo "b2: $(cat "$S"/b2/tpl_*.tsv | wc -l) rows in 3 files, rc=$rc" > "${RUN_DIR:?}/headline.txt"
exit $rc
