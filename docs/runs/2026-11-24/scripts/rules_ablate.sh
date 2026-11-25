#!/bin/bash
# q3 (2026-11-24): writes ablated copies of run 2026-11-24-ladder100's rules for floor_parts.sh RULES_FROM, as
# <out>/<arm>/s<salt>_l<loop>.txt. Modes: `leave` drops the rules whose left side has only and/or/xor (it can fire on a
# pure-boolean term) and whose right side has add, sub, shl1 or shr1 (it takes the term out of the boolean operators);
# `bool` drops every rule whose left side has only and/or/xor. Prints the rules dropped per arm.
# Usage: rules_ablate.sh <leave|bool> <out dir> <arm...>   (arm R is the A side, as in floor_parts.sh)
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-24-ladder100"
mode=$1 out=$2; shift 2
case $mode in
  leave) keep='!($1 !~ /(add|sub|shl1|shr1)\(/ && $2 ~ /(add|sub|shl1|shr1)\(/)' ;;
  bool) keep='$1 ~ /(add|sub|shl1|shr1)\(/' ;;
  *) echo "mode leave or bool"; exit 2 ;;
esac
for a in "$@"; do
  src=$a side=B; [ $a = R ] && { src=S1650; side=A; }
  mkdir -p "$out/$a"; dropped=0
  for s in 1 2 3; do for l in 1 2 3; do
    f="$L/$src/s${s}_$side/cold_streams_streams_${l}_none/rules.txt"
    awk -F ' -> ' "$keep" "$f" > "$out/$a/s${s}_l${l}.txt"
    dropped=$((dropped + $(grep -c . "$f") - $(grep -c . "$out/$a/s${s}_l${l}.txt")))
  done; done
  echo "rules_ablate $mode: $a dropped $dropped rules over 9 loops"
done
