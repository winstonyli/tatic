#!/bin/bash
# ltw_sample_check.sh: ltw_sample.sh visits each salt's laws by stride 7, finds 10 a salt that B frees and P does not,
# full-checks them under B and passes on found >= 30 and built >= 90% (a stub exe answers from tags on each law line).
# Three full sample runs, about two minutes: a process start costs about a quarter second here.
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
fail=0
ok() { [ "$2" = ok ] || { echo "FAIL: $1"; fail=1; }; }
# the stub (builtins only) reads its arm and salt from the rules file ("B1".."B3", "P1".."P3") and the law's tags after
# `x = y`, each for salt <s>: n<s> B does not prove it; m<s> B proves it by machine (not free); p<s> P frees it; b<s> B's
# full check panics (exit 101); and x: P prints no CHECKED line
cat > "$t/stub" <<'EOF'
#!/bin/bash
read -r law < "$CHECK_LAWFILE"; read -r rules < "$CHECK_RULES"; arm=${rules:0:1}; s=${rules:1:1}
tags=" ${law#*= y} "; tags=${tags//$'\r'/}
has() { [[ "$tags" == *" $1 "* ]]; }
said() { echo "CHECKED $1 laws kernel-checked ($2 with no whole-term machine proof), $3 not proved, 0 used up the rule budget"; }
if [ "$arm" = P ]; then has x && exit 0; has "p$s" && said 1 1 0 || said 1 0 0; exit 0; fi
[ -z "$CHECK_FAST" ] && has "b$s" && { echo "panicked in ck" >&2; exit 101; }
has "n$s" && { said 0 0 1; exit 0; }
has "m$s" && { said 1 0 0; exit 0; }
said 1 1 0
EOF
chmod +x "$t/stub"
for s in 1 2 3; do
  for a in B A; do mkdir -p "$t/g/s${s}_$a/cold_streams_streams_3_none"; done
  echo "B$s" > "$t/g/s${s}_B/cold_streams_streams_3_none/rules.txt"; echo "P$s" > "$t/g/s${s}_A/cold_streams_streams_3_none/rules.txt"
done
# laws <count> [index tag]...: a header line, then <count> laws `x = y` with the given tags
laws() {
  local n=$1 i; shift; local -A tag
  while [ $# -gt 0 ]; do tag[$1]="${tag[$1]} $2"; shift 2; done
  echo "held lt laws of size 11"
  for ((i = 0; i < n; i++)); do echo "x = y${tag[$i]}"; done
}
run() { rm -rf "$t/out"; LTW_HELD="$t/laws.txt" RUN_DIR="$t" bash "$here/ltw_sample.sh" "$t/stub" "$t/g" "$t/out" 2>&1; }

# 30 laws; every salt visits 0 7 14 21 28 5 12 19 26 3 17 24 ... In salt 1, law 0 is machine-proved and law 7 freed by P
# too (skipped), and law 14 fails its full check; laws 0 fail theirs in salts 2 and 3: 27 of 30 built. An inherited
# CHECK_FAST must not reach the full checks (else the stub's panics vanish and 30 build)
laws 30 0 m1 7 p1 14 b1 0 b2 0 b3 > "$t/laws.txt"; rm -f "$t/headline.txt"; out=$(CHECK_FAST=1 run); rc=$?
ok "pass" "$([ $rc = 0 ] && [ "$(echo "$out" | tail -1)" = "sample: PASS" ] && echo ok)"
ok "skip: salt line" "$(echo "$out" | grep -qx 'salt 1: visited 12 found 10 also_freed_by_P 1 built 9' && echo ok)"
ok "boundary: 27 of 30 totals" "$(echo "$out" | grep -qx 'sample: found 30 built 27 also_freed_by_P 1' && echo ok)"
ok "headline" "$([ "$(cat "$t/headline.txt" 2>/dev/null)" = "sample: PASS" ] && echo ok)"
ok "a full check per found law" "$(grep -qx '14 exit 101 proved - free -' "$t/out/s1/full.txt" 2>/dev/null && echo ok)"

# ltw_followup.sh over that sample, the stub as both exes (it reads only a law file's first law, so a one-process check
# answers for law 0: not free in salt 1, m1). 32 laws visited, 31 free one a process; the gate's loop-3 count is 7 a salt
for s in 1 2 3; do echo "3 lt 30 7 23" > "$t/g/s${s}_B/held_lt_bands.txt"; done
fo=$(LTW_HELD="$t/laws.txt" RUN_DIR= bash "$here/ltw_followup.sh" "$t/stub" "$t/stub" "$t/g" "$t/out" "$t/fo" 2>&1); rc=$?
ok "followup: a1" "$(echo "$fo" | grep -qx 'a1: found 30 built new 27 old 27' && echo ok)"
ok "followup: a2" "$([ $rc = 0 ] && echo "$fo" | grep -qx 'a2: visited 32 free one-a-process new 31 old 31, one process new 2 old 2; held 90 one process new 2 gate old 21' && echo ok)"

laws 30 0 m1 7 p1 14 b1 0 b2 0 b3 21 b1 > "$t/laws.txt"; out=$(run); rc=$?
ok "boundary: 26 of 30 fails" "$([ $rc = 1 ] && [ "$(echo "$out" | tail -1)" = "sample: FAIL (built 26 of 30 < 90%)" ] && echo ok)"

# 21 lines (a multiple of 7) but 20 laws: no refusal; salt 2 has only 9 laws B frees
laws 20 1 n2 2 n2 3 n2 4 n2 5 n2 6 n2 7 n2 8 n2 9 n2 10 n2 11 n2 > "$t/laws.txt"; out=$(run); rc=$?
ok "stride: visit order" "$([ "$(tr '\n' ' ' 2>/dev/null < "$t/out/s1/visits.txt")" = "0 7 14 1 8 15 2 9 16 3 " ] && echo ok)"
ok "shortfall: salt line" "$(echo "$out" | grep -qx 'salt 2: visited 20 found 9 also_freed_by_P 0 built 9' && echo ok)"
ok "shortfall" "$([ $rc = 1 ] && [ "$(echo "$out" | tail -1)" = "sample: FAIL (found 29 < 30)" ] && echo ok)"

laws 30 > "$t/laws.txt"; mv "$t/g/s2_A/cold_streams_streams_3_none/rules.txt" "$t/rules.bak"; out=$(run); rc=$?
mv "$t/rules.bak" "$t/g/s2_A/cold_streams_streams_3_none/rules.txt"
ok "refusal: missing rules file" "$([ $rc = 2 ] && echo "$out" | tail -1 | grep -q '^sample: REFUSED: missing' && echo ok)"
laws 30 0 x > "$t/laws.txt"; out=$(run); rc=$?
ok "refusal: P prints no CHECKED line" "$([ $rc = 2 ] && echo "$out" | tail -1 | grep -q "^sample: REFUSED: P's fast check" && echo ok)"
laws 28 > "$t/laws.txt"; out=$(run); rc=$?
ok "refusal: a law count divisible by 7" "$([ $rc = 2 ] && echo "$out" | tail -1 | grep -q '^sample: REFUSED: 28 laws' && echo ok)"

[ $fail = 0 ] && echo "ltw_sample_check: ok"
exit $fail
