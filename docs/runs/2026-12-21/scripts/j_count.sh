#!/bin/bash
# j4: retired instructions (icount.ps1, 3 runs a batch, CPU 4) of j_ed.py's pipeline-only arms over the typed family: z (generate and parse only),
# a (each term as written), b (applied term only where its least typed count differs from its leading-lam/rec count), c (every term applied);
# exe j_on.exe (second attempt on), and in j_off.exe (second attempt removed) z, a and b (b there is arm d). Two batches, arms interleaved.
# Ran as <scratch>/j/j_count.sh (run.ps1) after j_run.sh built the exes; outputs <scratch>/j/count_<exe>_<arm>_<batch>.txt.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad"
J="$S/j"
rc=0
for r in 1 2; do
  for pair in on:a on:b on:c off:b on:z off:z off:a; do
    e=${pair%%:*}; a=${pair##*:}
    powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$J/j_$e.exe")" -Runs 3 -Cpu 4 -ExeArgs --ignored,j4_arm_$a > "$J/count_${e}_${a}_$r.txt" 2>&1 || rc=1
  done
done
echo "j4 rc=$rc; $(for f in "$J"/count_*.txt; do echo -n "$(basename $f .txt) $(grep -a 'best' "$f" | tail -1) | "; done)" > "${RUN_DIR:?}/headline.txt"
exit $rc
