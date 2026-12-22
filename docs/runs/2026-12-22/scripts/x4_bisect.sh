#!/bin/bash
# x4: six more bisection steps between 1,000,000 (ok) and 3,250,000 (trap) for the compiled t9 (spike exe) and t2
# (no-spike exe), CHECK_STACK thread, one process per depth. Output: bisect.txt (each step, then a BIS line per term).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/x4"
: > "$S/bisect.txt"
bis() {
  name=$1; exe=$2; lo=1000000; hi=3250000
  src=$(grep "^$name" "$S/terms.tsv" | cut -f2)
  for k in 1 2 3 4 5 6; do
    mid=$(( (lo+hi)/2 ))
    out=$(X4_SRC="$src" X4_THREAD=big X4_WHICH=jit X4_D=$mid timeout 120 "$S/$exe" --ignored --nocapture x4_depth 2>&1 | grep -a '^X4R')
    echo "$name d=$mid $(echo "$out" | cut -f4,5)" >> "$S/bisect.txt"
    case "$out" in *"Ok("*) lo=$mid;; *) hi=$mid;; esac
  done
  echo "BIS $name ok=$lo fail=$hi" >> "$S/bisect.txt"
}
bis t9_name_in_inner_lam_k3t20 x4_spike.exe
bis t2_cps_closure_chain x4_nospike.exe
