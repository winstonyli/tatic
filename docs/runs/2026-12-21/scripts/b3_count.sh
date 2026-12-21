#!/bin/bash
# b3: retired instructions of the typed family's 1918 terms through the compile pipeline alone (test b3_family_compile),
# z1's second attempt on and off, 3 runs each in the order on, off, on, off (icount.ps1, CPU 4). Ran as <scratch>/b3/count.sh (run.ps1).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/b3"
rc=0
for r in 1 2; do for arm in on off; do
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$S/b3$arm.exe")" -Runs 3 -Cpu 4 -ExeArgs --ignored,b3_family_compile > "$S/count_${arm}_$r.txt" 2>&1 || rc=1
done; done
echo "b3 counts rc=$rc: $(for f in "$S"/count_*.txt; do echo -n "$(basename $f .txt) $(grep -a 'best' "$f" | tail -1) | "; done)" > "${RUN_DIR:?}/headline.txt"
exit $rc
