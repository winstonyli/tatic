#!/bin/bash
# v3: depth grid + two bisection steps of compiled name recursion, each (term, thread, depth, engine) in its own process.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/v3"
EXE="$S/v3_tests.exe"
OUT="$S/v3_out.txt"
: > "$OUT"
run() { # term thread which d -> prints OK / FAIL / ABORT, logs the line
  V3_TERM=$1 V3_THREAD=$2 V3_WHICH=$3 V3_D=$4 timeout 300 "$EXE" --ignored --nocapture v3_depth > "$S/tmp.txt" 2>&1
  rc=$?
  line=$(grep -a "^V3R" "$S/tmp.txt" | head -1)
  echo "RUN term=$1 thread=$2 which=$3 d=$4 rc=$rc $line" >> "$OUT"
  if [ $rc -ne 0 ]; then grep -a -i -E "overflow|panicked|signal|error|0xc" "$S/tmp.txt" | head -2 >> "$OUT"; echo ABORT; return; fi
  res=$(echo "$line" | cut -f5)
  case "$res" in "Ok("*) echo OK;; *) echo FAIL;; esac
}
for th in big small; do
 for t in 0 1 2 3; do  # index into V3_TERMS: 0 = k3 term 0, 1 = term 19, 2 = term 20, 3 = term 21
  for w in jit eval; do
   if [ $w = eval ] && [ $th = small ]; then continue; fi
   lo=0; hi=0
   for d in 100 1000 10000 100000 1000000 10000000 100000000; do
     r=$(run $t $th $w $d)
     if [ "$r" = OK ]; then lo=$d; else hi=$d; break; fi
   done
   if [ $hi != 0 ] && [ $lo != 0 ]; then
     for k in 1 2; do
       mid=$(( (lo+hi)/2 )); r=$(run $t $th $w $mid)
       if [ "$r" = OK ]; then lo=$mid; else hi=$mid; fi
     done
   fi
   echo "SUMMARY term=$t thread=$th which=$w deepest_ok=$lo first_fail=$hi" >> "$OUT"
  done
 done
done
echo "v3 grid: $(grep -c '^RUN' "$OUT") runs" > "${RUN_DIR:?}/headline.txt"
