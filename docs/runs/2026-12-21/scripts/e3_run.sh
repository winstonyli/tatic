#!/bin/bash
# e3: with the second attempt tried only after a `Kind` decline: the jit tests, the pinned typed family (golden
# unchanged = no verdict moved) and the 4391 templates replayed (census_replay) for comparison with z1's replay
# (<scratch>/b2/tpl_z1.tsv). Output <scratch>/e3/. Ran as <scratch>/e3/run.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
cd "C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
cargo test -p tatic -j 6 --lib -- jit the_typed_family_is_answered_as_pinned > "$S/e3/tests.txt" 2>&1; rc=$?
export TATIC_REPLAY_IN="$(cygpath -w "$S/b2/templates_h.tsv")" TATIC_REPLAY_PIPELINE=1 TATIC_REPLAY_OUT="$(cygpath -w "$S/e3/tpl_e3.tsv")"
cargo test -p tatic -j 6 --lib -- --ignored --nocapture census_replay > "$S/e3/tpl.log" 2>&1 || rc=1
echo "e3: $(grep -a '^test result' "$S/e3/tests.txt" | head -1); templates $(wc -l < "$S/e3/tpl_e3.tsv") rows, $(diff <(cut -f1-3 "$S/b2/tpl_z1.tsv") <(cut -f1-3 "$S/e3/tpl_e3.tsv") | grep -c '^[<>]') differing lines vs z1; rc=$rc" > "${RUN_DIR:?}/headline.txt"
exit $rc
