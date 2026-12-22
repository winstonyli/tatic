#!/bin/bash
# x4: depth grid for tail-call shapes. Each (term, depth, engine) in its own process of the x4_depth probe
# (x4_probe.diff in this dir), the way docs/runs/2026-12-21/scripts/v3_run.sh does it. Powers of ten 10^1..10^8 then
# two bisection steps between the deepest ok and the first fail, per (term, engine). Thread: CHECK_STACK ("big").
# usage: EXE=<test exe> OUT=<out file> TERMS=<file, one "name<TAB>source" per line> bash x4_run.sh [which-names...]
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/x4"
: "${EXE:?}" "${OUT:?}" "${TERMS:?}"
: > "$OUT"
one() { # name src which d -> OK / FAIL / ABORT
  X4_SRC="$2" X4_THREAD=big X4_WHICH=$3 X4_D=$4 timeout 240 "$EXE" --ignored --nocapture x4_depth > "$S/tmp_$$.txt" 2>&1
  rc=$?
  line=$(grep -a "^X4R" "$S/tmp_$$.txt" | head -1)
  echo "RUN name=$1 which=$3 d=$4 rc=$rc $line" >> "$OUT"
  if [ $rc -eq 124 ]; then echo TIMEOUT; return; fi
  if [ $rc -ne 0 ]; then grep -a -i -E "overflow|panicked|signal|0xc" "$S/tmp_$$.txt" | head -2 >> "$OUT"; echo ABORT; return; fi
  case "$line" in *"Ok("*) echo OK;; *) echo FAIL;; esac
}
while IFS=$'\t' read -r name src; do
  [ -z "$name" ] && continue
  if [ $# -gt 0 ]; then case " $* " in *" $name "*) ;; *) continue;; esac; fi
  for w in jit eval; do
    lo=0; hi=0
    for d in 10 100 1000 10000 100000 1000000 10000000 100000000; do
      r=$(one "$name" "$src" $w $d)
      if [ "$r" = TIMEOUT ]; then hi=TIMEOUT; break; fi
      if [ "$r" = OK ]; then lo=$d; else hi=$d; break; fi
    done
    if [ $hi != 0 ] && [ $hi != TIMEOUT ] && [ $lo != 0 ]; then
      for k in 1 2; do
        mid=$(( (lo+hi)/2 )); r=$(one "$name" "$src" $w $mid)
        if [ "$r" = OK ]; then lo=$mid; else hi=$mid; fi
      done
    fi
    echo "SUMMARY name=$name which=$w deepest_ok=$lo first_fail=$hi" >> "$OUT"
  done
done < "$TERMS"
echo "x4 grid: $(grep -c '^RUN' "$OUT") runs" > "${RUN_DIR:-$S}/headline.txt"
rm -f "$S/tmp_$$.txt"
