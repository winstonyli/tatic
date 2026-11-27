#!/bin/bash
# p2 (2026-11-27): why n1's C2 has training M 402 against A's 299. Re-checks each served window of n1's arms with that
# window's rules (none, then mine 0's, then mines 0 and 1's: the driver's `serve`), the whole window and its laws naming `lt`
# and not apart, with each arm's own exe. The whole window must repeat the arm's m.tsv. Usage: under run.ps1: trainsplit.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; N="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-n1-ltapart/C2"
chk() { # <exe> <rules> <laws> -> M (proved - free + not proved)
  local line; line=$(env CHECK_FAST=1 CHECK_RULES="$(cygpath -w "$2")" CHECK_LAWFILE="$(cygpath -w "$3")" "$1" rule-set-kernel-check < /dev/null 2>&1 | grep '^CHECKED ')
  [ -n "$line" ] || { echo x; return; }
  local p f n; p=$(sed -E 's/^CHECKED ([0-9]+) .*/\1/' <<< "$line"); f=$(sed -E 's/.*\(([0-9]+) with.*/\1/' <<< "$line"); n=$(sed -E 's/.*\), ([0-9]+) not proved.*/\1/' <<< "$line")
  echo $((p - f + n))
}
one() { # <salt> <arm> <loop> <window index>
  local s=$1 arm=$2 l=$3 w=$4 exe d t r
  [ $arm = A ] && exe="$X/A1.exe" || exe="$X/C2.exe"
  d="$N/s${s}_$arm/cold_streams_streams_${l}_none"; t="$RUN_DIR/w/s${s}_${arm}_${l}_$w"; mkdir -p "$t"; r="$t/rules.txt"; : > "$r"
  for k in $(seq 0 $((w - 1))); do grep '^chosen' "$d/mine_$k.results" | cut -f2 >> "$r"; done
  grep 'lt(' "$d/laws_serve_$((w * 100)).txt" > "$t/lt.txt"; grep -v 'lt(' "$d/laws_serve_$((w * 100)).txt" > "$t/free.txt"
  local want; want=$(sed -n "$((w + 1))p" "$d/m.tsv" | cut -f2)
  echo "s$s $arm l$l w$w tsv $want whole $(chk "$exe" "$r" "$d/laws_serve_$((w * 100)).txt") free $(chk "$exe" "$r" "$t/free.txt") lt $(chk "$exe" "$r" "$t/lt.txt") laws $(grep -c . "$t/free.txt")/$(grep -c . "$t/lt.txt")" > "$t/row"
}
for s in "$@"; do for arm in A B; do for l in 1 2 3; do for w in 0 1 2; do
  while [ "$(jobs -rp | wc -l)" -ge 4 ]; do wait -n; done; one $s $arm $l $w &
done; done; done; done; wait
cat "$RUN_DIR"/w/*/row | sort -V > "$RUN_DIR/rows.txt"
awk '{a=$2; t[a]+=$6; wh[a]+=$8; fr[a]+=$10; lt[a]+=$12; if ($6 != $8) bad++} END {for (a in t) printf "%s: tsv %d whole %d free %d lt %d; ", a, t[a], wh[a], fr[a], lt[a]; printf "mismatched windows %d\n", bad + 0}' "$RUN_DIR/rows.txt" > "$RUN_DIR/headline.txt"
cat "$RUN_DIR/headline.txt"
