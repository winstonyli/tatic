#!/bin/bash
# ltw_sample.sh <exe> <gate run dir> <out dir>: the lt-word closure sample, spec docs/superpowers/specs/2026-11-19-lt-word-spike-design.md
# "Stage 1" item 5. Per salt, visits the held lt laws (LTW_HELD, default crates/church-bv/data/held_lt.txt) at 7k mod L until
# 10 are found that B frees and P does not (fast held checks, one law a process), then full-checks those under B. PASS iff
# found >= 30 and built >= 90%. Exit 0 PASS, 1 FAIL, 2 REFUSED; ltw_sample_check.sh tests it. Per law i of salt s:
# <out dir>/s<s>/<i>.law.txt and its check logs; visits.txt and full.txt per salt. Builtins only per law (a process start
# costs about a quarter second here): one exe run per check.
here="$(cd "$(dirname "$0")" && pwd)"
exe=$1; g=$2; out=$3
finish() { echo "$1"; [ -n "$RUN_DIR" ] && echo "$1" > "$RUN_DIR/headline.txt"; exit "$2"; }
refuse() { finish "sample: REFUSED: $1" 2; }
[ $# = 3 ] && [ -f "$exe" ] && [ -d "$g" ] || refuse "usage: ltw_sample.sh <exe> <gate run dir> <out dir>"
held=${LTW_HELD:-$here/../../crates/church-bv/data/held_lt.txt}
. "$here/ltw_chk.sh"
[ -s "$held" ] || refuse "missing $held"
rules() { echo "$g/s$1_$2/cold_streams_streams_3_none/rules.txt"; } # B's rules (salt, B); P's are A's (salt, A)
for s in 1 2 3; do for a in B A; do r=$(rules $s $a); [ -s "$r" ] || refuse "missing $r"; done; done
# the laws are the lines holding " = ", as read_laws reads them (held_lt.txt has a header line)
laws=(); while IFS= read -r l; do l=${l%$'\r'}; [[ $l == *" = "* ]] && laws+=("$l"); done < "$held"
L=${#laws[@]}
[ "$L" -gt 0 ] && [ $((L % 7)) != 0 ] || refuse "$L laws: the stride 7 must be coprime to the law count"
ltw_init "$out"; mkdir -p "$out/s1" "$out/s2" "$out/s3"
F=0; B=0; A=0
for s in 1 2 3; do
  rb=$(cygpath -w "$(rules $s B)"); rp=$(cygpath -w "$(rules $s A)"); o=$out/s$s
  : > "$o/visits.txt"; : > "$o/full.txt"
  v=0; f=0; a=0; b=0; found=()
  for ((k = 0; k < L && f < 10; k++)); do
    i=$((7 * k % L)); echo "${laws[$i]}" > "$o/$i.law.txt"; echo "$i" >> "$o/visits.txt"; v=$((v + 1))
    chk "$rb" "$o/$i.law.txt" "$o/$i.b_fast.log"
    [ "$P" = - ] && refuse "B's fast check, salt $s law $i: no CHECKED line ($o/$i.b_fast.log)"
    [ "$P" = 1 ] && [ "$FR" = 1 ] || continue
    chk "$rp" "$o/$i.law.txt" "$o/$i.p_fast.log"
    [ "$P" = - ] && refuse "P's fast check, salt $s law $i: no CHECKED line ($o/$i.p_fast.log)"
    if [ "$P" = 1 ] && [ "$FR" = 1 ]; then a=$((a + 1)); else f=$((f + 1)); found+=("$i"); fi
  done
  for i in "${found[@]}"; do
    chk "$rb" "$o/$i.law.txt" "$o/$i.b_full.log" full
    [ "$X" = 0 ] && [ "$P" = 1 ] && [ "$FR" = 1 ] && b=$((b + 1))
    echo "$i exit $X proved $P free $FR" >> "$o/full.txt"
  done
  echo "salt $s: visited $v found $f also_freed_by_P $a built $b"
  F=$((F + f)); B=$((B + b)); A=$((A + a))
done
echo "sample: found $F built $B also_freed_by_P $A"
[ "$F" -ge 30 ] || finish "sample: FAIL (found $F < 30)" 1
[ $((B * 10)) -ge $((F * 9)) ] || finish "sample: FAIL (built $B of $F < 90%)" 1
finish "sample: PASS" 0
