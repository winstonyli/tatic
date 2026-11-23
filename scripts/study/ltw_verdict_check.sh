#!/bin/bash
# ltw_verdict_check.sh: ltw_verdict.sh reads cells A, B and P and prints the lt-word stage-1 verdict (fixture cells inline).
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
fail=0
ok() { [ "$2" = ok ] || { echo "FAIL: $1"; fail=1; }; }
# cellw <dir> <held> <held_lt> [none]: a cell's files; its held_bands.txt rows for loops 1-3 (and the table's with `none`)
cellw() {
  mkdir -p "$1"; echo 0 > "$1/failed"; echo "$2" > "$1/held.txt"; echo "$3" > "$1/held_lt_total.txt"
  for l in 1 2 3; do echo "$l 11 10 5 5"; echo "$l 13 10 4 6"; done > "$1/held_bands.txt"
  [ "$4" = none ] && { echo "none 11 10 2 8"; echo "none 13 10 1 9"; } >> "$1/held_bands.txt"
}
# strag <cell dir> <loop> <n>: n distinct straggler lines with an lt below a root, in the loop's mine_0.log
strag() {
  local d="$1/cold_streams_streams_$2_none"; mkdir -p "$d"
  for i in $(seq 1 "$3"); do echo "RULEMINER straggler law$i: and(lt(x, y), sub(z, $i)) = 0 (1 machine proofs, 3.2us)"; done > "$d/mine_0.log"
}
# fixture <dir> <B held_lt salt 1> <salt 2> <salt 3>: P 1000 and control 100 per salt, B control 99, A = P, 25 stragglers a loop
fixture() {
  local b=("" "$2" "$3" "$4")
  for s in 1 2 3; do
    cellw "$1/g/s${s}_A" 100 1000 none; cellw "$1/p/s${s}_P" 100 1000; cellw "$1/g/s${s}_B" 99 "${b[$s]}"
    for l in 1 2 3; do strag "$1/g/s${s}_A" $l 25; strag "$1/g/s${s}_B" $l 25; done
  done
}
v() { bash "$here/ltw_verdict.sh" "$1/g" "$1/p" 2>&1; }
last() { v "$1" | tail -1; }

fixture "$t/yes" 900 900 900
out=$(v "$t/yes")
ok "yes" "$([ "$(echo "$out" | tail -1)" = "verdict: YES" ] && echo ok)"
ok "yes salt line" "$(echo "$out" | grep -qx 'salt 1: held_lt cut 0.1000; control P 100 cut 0.0100' && echo ok)"
ok "yes pooled line" "$(echo "$out" | grep -qx 'held_lt A 3000 P 3000 B 2700 cut 0.1000; control cut 0.0100' && echo ok)"
fixture "$t/small" 960 960 960
ok "real but small" "$([ "$(last "$t/small")" = "verdict: REAL BUT SMALL" ] && echo ok)"
fixture "$t/no" 900 1010 900
ok "no" "$([ "$(last "$t/no")" = "verdict: NO" ] && echo ok)"
# thresholds compare unrounded cuts: 0.07996 is under 8% though it prints 0.0800, and 0.01004 beats the control's 0.0100
# hl <dir> <A and P held_lt> <B held_lt>: the same held_lt counts in every salt
hl() { for s in 1 2 3; do echo "$2" > "$1/g/s${s}_A/held_lt_total.txt"; echo "$2" > "$1/p/s${s}_P/held_lt_total.txt"; echo "$3" > "$1/g/s${s}_B/held_lt_total.txt"; done; }
fixture "$t/r8" 900 900 900; hl "$t/r8" 25000 23001
ok "under 8% unrounded" "$([ "$(last "$t/r8")" = "verdict: REAL BUT SMALL" ] && echo ok)"
fixture "$t/rc" 900 900 900; hl "$t/rc" 100000 98996
ok "over the control unrounded" "$([ "$(last "$t/rc")" = "verdict: REAL BUT SMALL" ] && echo ok)"

# salt 2 (failing) loop 3: 18 plain lines and one UNPROVED (counted), two duplicates and a root-only lt (not counted)
fixture "$t/un" 900 1010 900
d="$t/un/g/s2_B/cold_streams_streams_3_none"
strag "$t/un/g/s2_B" 3 18
{ echo "RULEMINER straggler lawU: and(lt(x, y), y) = 0 (2 machine proofs, 9.1us, UNPROVED)"
  echo "RULEMINER straggler law1: and(lt(x, y), sub(z, 1)) = 0 (1 machine proofs, 3.2us)"
  echo "RULEMINER straggler law2b: and(lt(x, y), sub(z, 2)) = 0 (4 machine proofs, 1.0us)"
  echo "RULEMINER straggler root: lt(x, y) = lt(0, y) (1 machine proofs, 3.2us)"; } >> "$d/mine_0.log"
out=$(v "$t/un")
ok "unanswered" "$([ "$(echo "$out" | tail -1)" = "verdict: NO, UNANSWERED (2/3)" ] && echo ok)"
ok "unanswered straggler line" "$(echo "$out" | grep -qx 'stragglers 2/3: A 25 B 19' && echo ok)"
# a failing salt whose loops are all supplied answers the no
cp -r "$t/un" "$t/sup"; echo 1005 > "$t/sup/g/s1_B/held_lt_total.txt"
ok "supplied failure" "$([ "$(last "$t/sup")" = "verdict: NO" ] && echo ok)"

fixture "$t/drift" 900 900 900
sed -i 's/^2 13 10 4 6$/2 13 10 4 7/' "$t/drift/g/s3_A/held_bands.txt"
ok "control drift" "$([ "$(last "$t/drift")" = "verdict: FINDING: A-P control 3/2 13" ] && echo ok)"
fixture "$t/off" 900 900 900
sed -i 's/^1 11 10 5 5$/1 11 10 5 6/; s/^2 11 10 5 5$/2 11 10 5 4/' "$t/off/g/s1_A/held_bands.txt"
ok "within-salt offset" "$(last "$t/off" | grep -q '^verdict: FINDING: A-P control 1/' && echo ok)"

fixture "$t/f" 900 900 900; echo 1 > "$t/f/p/s2_P/failed"
out=$(v "$t/f"); rc=$?
ok "a failed cell is refused" "$([ $rc = 2 ] && echo "$out" | tail -1 | grep -q '^verdict: REFUSED' && echo ok)"
fixture "$t/m" 900 900 900; rm "$t/m/g/s1_B/held_lt_total.txt"
ok "a missing file is refused" "$(last "$t/m" | grep -q '^verdict: REFUSED' && echo ok)"
fixture "$t/ml" 900 900 900; rm "$t/ml/g/s2_B/cold_streams_streams_1_none/mine_0.log"
ok "a missing mine log is refused" "$(last "$t/ml" | grep -q '^verdict: REFUSED' && echo ok)"

fixture "$t/ch" 900 900 900
{ echo "RULEMINER chosen (+3 fixed, -40 size): and(lt(x, y), lt(y, x)) -> 0"
  echo "RULEMINER chosen (+1 fixed, -2 size): lt(x, x) -> lt(y, y)"; } >> "$t/ch/g/s1_B/cold_streams_streams_1_none/mine_0.log"
out=$(v "$t/ch")
ok "chosen: the nested lt rule" "$(echo "$out" | grep -qx 'chosen 1/1: and(lt(x, y), lt(y, x)) -> 0' && echo ok)"
ok "chosen: no root-only lt rule" "$([ "$(echo "$out" | grep -c '^chosen')" = 1 ] && echo ok)"

[ $fail = 0 ] && echo "ltw_verdict_check: ok"
exit $fail
