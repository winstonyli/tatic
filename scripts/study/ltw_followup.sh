#!/bin/bash
# ltw_followup.sh <old exe> <new exe> <gate run dir> <sample dir> <out dir>: two follow-ups to the lt-word item 5 sample
# (<sample dir> is ltw_sample.sh's out dir, made with <new exe>; <old exe> is the gate's B, built before witnessed's lt
# arm). Per salt, under B's rules (<gate>/s<s>_B, loop 3):
#   a1: each found law's full check under <old exe>, beside <new exe>'s from the sample's full.txt;
#   a2: the visited laws' free count (held fast check) one law a process and all in one process, under each exe (the
#       sample holds <new exe>'s one-a-process logs), and the whole held set in one process under <new exe>, beside the
#       gate's count under <old exe> (held_lt_bands.txt, loop 3).
# Prints one line per salt and question, then a total line each. Exit 0, or 2 REFUSED; ltw_chk.sh holds the check.
here="$(cd "$(dirname "$0")" && pwd)"
old=$1; new=$2; g=$3; sd=$4
refuse() { echo "followup: REFUSED: $1"; [ -n "$RUN_DIR" ] && echo "followup: REFUSED: $1" > "$RUN_DIR/headline.txt"; exit 2; }
[ $# = 5 ] && [ -f "$old" ] && [ -f "$new" ] && [ -d "$g" ] && [ -d "$sd" ] || refuse "usage: ltw_followup.sh <old exe> <new exe> <gate run dir> <sample dir> <out dir>"
held=${LTW_HELD:-$here/../../crates/church-bv/data/held_lt.txt}
. "$here/ltw_chk.sh"
ltw_init "$5"
laws=(); while IFS= read -r l; do l=${l%$'\r'}; [[ $l == *" = "* ]] && laws+=("$l"); done < "$held"
printf '%s\n' "${laws[@]}" > "$out/held.txt"
t1=0; t1n=0; tf=0; tv=0; tsn=0; tso=0; tbn=0; tbo=0; tan=0; tag=0
for s in 1 2 3; do
  o=$out/s$s; mkdir -p "$o"; rb=$(cygpath -w "$g/s${s}_B/cold_streams_streams_3_none/rules.txt")
  [ -s "$sd/s$s/full.txt" ] && [ -s "$sd/s$s/visits.txt" ] || refuse "missing $sd/s$s/full.txt or visits.txt"
  # a1
  exe=$old; b=0; bn=0; f=0; : > "$o/full_old.txt"
  while read -r i _ xn _ pn _ fn; do
    f=$((f + 1)); [ "$xn" = 0 ] && [ "$pn" = 1 ] && [ "$fn" = 1 ] && bn=$((bn + 1))
    echo "${laws[$i]}" > "$o/$i.law.txt"; chk "$rb" "$o/$i.law.txt" "$o/$i.old_full.log" full
    [ "$X" = 0 ] && [ "$P" = 1 ] && [ "$FR" = 1 ] && b=$((b + 1))
    echo "$i exit $X proved $P free $FR" >> "$o/full_old.txt"
  done < "$sd/s$s/full.txt"
  echo "salt $s a1: found $f built new $bn old $b"
  # a2: one law a process (new from the sample's logs, old run here), then all visited laws in one process
  v=0; sn=0; so=0; : > "$o/visited.txt"; exe=$old
  while read -r i; do
    v=$((v + 1)); echo "${laws[$i]}" >> "$o/visited.txt"
    said "$sd/s$s/$i.b_fast.log"; [ "$FR" = - ] && refuse "no CHECKED line in $sd/s$s/$i.b_fast.log"; sn=$((sn + FR))
    echo "${laws[$i]}" > "$o/$i.law.txt"; chk "$rb" "$o/$i.law.txt" "$o/$i.old_fast.log"
    [ "$FR" = - ] && refuse "old fast check, salt $s law $i: no CHECKED line"; so=$((so + FR))
  done < "$sd/s$s/visits.txt"
  exe=$new; chk "$rb" "$o/visited.txt" "$o/visited.new.log"; bn_=$FR
  exe=$old; chk "$rb" "$o/visited.txt" "$o/visited.old.log"; bo_=$FR
  [ "$bn_" = - ] || [ "$bo_" = - ] && refuse "salt $s: a one-process check printed no CHECKED line"
  echo "salt $s a2: visited $v free one-a-process new $sn old $so, one process new $bn_ old $bo_"
  exe=$new; chk "$rb" "$out/held.txt" "$o/held.new.log"; an=$FR
  [ "$an" = - ] && refuse "salt $s: the whole-set check printed no CHECKED line"
  read -r _ _ _ ag _ < <(grep '^3 lt ' "$g/s${s}_B/held_lt_bands.txt")
  echo "salt $s a2: held ${#laws[@]} free one process new $an, gate old $ag"
  t1=$((t1 + b)); t1n=$((t1n + bn)); tf=$((tf + f)); tv=$((tv + v)); tsn=$((tsn + sn)); tso=$((tso + so))
  tbn=$((tbn + bn_)); tbo=$((tbo + bo_)); tan=$((tan + an)); tag=$((tag + ag))
done
echo "a1: found $tf built new $t1n old $t1"
echo "a2: visited $tv free one-a-process new $tsn old $tso, one process new $tbn old $tbo; held $((3 * ${#laws[@]})) one process new $tan gate old $tag"
h="followup: a1 built new $t1n old $t1 of $tf; a2 visited $tv free single new $tsn old $tso, batch new $tbn old $tbo; held new $tan gate $tag"
echo "$h"; [ -n "$RUN_DIR" ] && echo "$h" > "$RUN_DIR/headline.txt"
exit 0
