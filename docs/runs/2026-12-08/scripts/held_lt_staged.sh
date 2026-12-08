#!/bin/bash
# r3 (2026-12-08): held-out M on crates/church-bv/data/held_lt.txt (this tree's) under four tables of one spike exe
# (docs/superpowers/spikes/2026-12-08-staged-table-one-list.patch): first-found; staged with shr1 before lt (the l1
# spike); staged with lt before shr1 (o2); the one list in three stages (the spec's). Usage, under run.ps1:
# held_lt_staged.sh <exe> <gate run's ab dir> <arm letter>; per table the nine loops' rules (salts and loops 1 to 3),
# three checks at a time, then no rules; prints `<table> rules <sum M> (<per salt>) table-alone <M> not-proved <n>`.
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
. "$root/scripts/gate/arm_env.sh"
exe=$1; src=$(cygpath -u "$2"); arm=$3; out=$(cygpath -u "$RUN_DIR"); laws=$(cygpath -w "$root/crates/church-bv/data/held_lt.txt")
m() { local l; l=$(grep '^CHECKED ' "$1") || { echo x; return; }; echo "$l" | sed -E 's/^CHECKED ([0-9]+) .*\(([0-9]+) with.*\), ([0-9]+) not proved.*/\1 \2 \3/' | awk '{print $1 - $2 + $3, $3}'; }
: > "$out/no_rules.txt"; fail=0
for v in first:first:spike:base shr1first:staged:spike:base ltfirst:staged:spike:ltfirst onelist:staged:stage:three; do
  IFS=: read -r name tab prec st <<< "$v"
  export L1_TABLE=$tab L1_PREC=$prec L1_STAGES=$st
  for s in 1 2 3; do
    for l in 1 2 3; do
      r="$src/s${s}_$arm/cold_streams_streams_${l}_none/rules.txt"
      [ -f "$r" ] || { echo "held_lt_staged: no $r"; exit 1; }
      mapfile -t e < <(held_env "$(cygpath -w "$r")" "$laws")
      env "${e[@]}" "$exe" rule-set-kernel-check < /dev/null > "$out/${name}_s${s}_l${l}.txt" 2>&1 &
    done
    wait
  done
  mapfile -t e < <(held_env "$(cygpath -w "$out/no_rules.txt")" "$laws")
  env "${e[@]}" "$exe" rule-set-kernel-check < /dev/null > "$out/${name}_table.txt" 2>&1
  tot=0; np=0; per=
  for s in 1 2 3; do
    ss=0
    for l in 1 2 3; do read -r a b <<< "$(m "$out/${name}_s${s}_l${l}.txt")"; [ "$a" = x ] && { fail=1; continue; }; ss=$((ss + a)); np=$((np + b)); done
    tot=$((tot + ss)); per="$per $ss"
  done
  read -r a b <<< "$(m "$out/${name}_table.txt")"; [ "$a" = x ] && fail=1
  echo "$name rules $tot ($per ) table-alone $a not-proved $np (table-alone $b)" | tee -a "$out/headline.txt"
done
[ $fail = 0 ]
