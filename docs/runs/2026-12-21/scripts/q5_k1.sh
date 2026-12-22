#!/bin/bash
# q5: run k1_arms (extended with the self-reference columns) from the copied exe.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q5m"
"$S/q5_tests.exe" --ignored --nocapture k1_arms > "$S/out_k1.txt" 2>&1
rc=$?
echo "q5 k1 rc=$rc; K1 rows $(grep -ac '^K1' "$S/out_k1.txt")" > "${RUN_DIR:?}/headline.txt"
exit $rc
