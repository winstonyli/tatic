#!/bin/bash
# d1 (2026-12-07), count 1: the held-out check of every loop of a gate run's arm, with the per-law lines kept (the gate
# drops them), so xnor_demand.py can count the unclosed laws that hold an xnor. Usage, from the worktree root under
# run.ps1: xnor_demand.sh <exe> <gate run's ab dir> <arm letter>; writes $RUN_DIR/s<salt>_l<loop>_<band>.txt (salts and
# loops 1 to 3, the four control bands) and, under no rules, $RUN_DIR/table_<band>.txt, four checks at a time. The
# held files are this tree's, whatever table <exe> has (count 2 runs a nine-operator exe on the same rules). Then:
# python -P docs/runs/2026-12-07/scripts/xnor_demand.py <RUN_DIR> < /dev/null
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
. "$root/scripts/gate/arm_env.sh"
exe=$1; src=$(cygpath -u "$2"); arm=$3; out=$(cygpath -u "$RUN_DIR")
for s in 1 2 3; do
  for l in 1 2 3; do
    r="$src/s${s}_$arm/cold_streams_streams_${l}_none/rules.txt"
    [ -f "$r" ] || { echo "xnor_demand: no $r"; exit 1; }
    for b in 11 13 15 17; do
      mapfile -t e < <(held_env "$(cygpath -w "$r")" "$(cygpath -w "$root/crates/church-bv/data/held_$b.txt")")
      env "${e[@]}" "$exe" rule-set-kernel-check < /dev/null > "$out/s${s}_l${l}_$b.txt" 2>&1 &
    done
    wait
  done
done
: > "$out/no_rules.txt" # the table alone
for b in 11 13 15 17; do
  mapfile -t e < <(held_env "$(cygpath -w "$out/no_rules.txt")" "$(cygpath -w "$root/crates/church-bv/data/held_$b.txt")")
  env "${e[@]}" "$exe" rule-set-kernel-check < /dev/null > "$out/table_$b.txt" 2>&1 &
done
wait
n=$(grep -l '^CHECKED ' "$out"/s?_l?_??.txt "$out"/table_??.txt | wc -l)
echo "xnor_demand: $n of 40 checks have a CHECKED line" | tee "$out/headline.txt"
[ "$n" = 40 ]
