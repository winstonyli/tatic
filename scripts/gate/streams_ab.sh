#!/bin/bash
# streams_ab.sh <exe A> <exe B> <salts...>: the gate on the streams (spec §9). Per salt, the cold sweep (extras
# on, 2 lanes, 6 scoring workers) with A and B, `JOBS` arms at a time (default 1; `ARM_CACHE` reuses arms), each a `runs run` (job
# CPU and wall) into $RUN_DIR/s<salt>_<A|B>; its job is stopped past `ARM_MB` (default 8192) MB of commit (`--max-mem-mb`; a size-11 class table needs about 16384). Then per loop the held-out M under the
# loop's final rules (every crates/church-bv/data/held_<band>.txt, HELD_BANDS; CHECK_FAST: the laws that still need a
# whole-term machine proof), and under no mined rules (the table alone, checked once per exe), per band to the arm's held_bands.txt; an arm's bands are checked at once. Per salt, as soon as both its arms are done: M, held-out M and job CPU of each arm, and whether each loop's rules agree; per arm, over its salts that passed, the totals, the
# lookup memo's peak (CLASS_MEMO), the largest peakproc, and per band the loops' and the table's free share and M per
# 1000 laws (`bands`; the held-out M of the totals and salt lines is the loops' over every band); per salt and per arm the work counts (the summed WORK lines,
# spec docs/superpowers/specs/2026-10-23-work-counts-design.md). Last line: loops with the same rules, and arms that
# failed (non-zero exit, no M, no WORK line, or a switch of its .exe.env that never took effect); exits 1 if any arm failed. Differing rules are reported, not failed.
# Untimed gates (the verdict is counts) run JOBS=3 with ARM_CACHE=%LOCALAPPDATA%\claude-runs\tatic\arm-cache, so an unchanged arm
# (HEAD) is copied, not rerun; JOBS=4 gave 1.85x the throughput of one at a time with the counts unchanged (docs/tier-cycle/,
# "Under load too"). Timed gates keep JOBS=1 and no cache.
# Held-out files are read from this tree and passed as CHECK_LAWFILE (the exe's baked copies only keep extras off them),
# so the arm key hashes them. crates/church-bv/data/held_lt.txt, when present, is scored in a wave of its own after the control bands, per loop to
# the arm's held_lt_bands.txt and its sum to held_lt_total.txt; the salt, total and bands lines read the control bands only.
# streams_ab.sh --held-only <exe> <source run dir> <source arm letter> <salts...>: cell P, no sweep and no table: per
# salt, <exe>'s held-out M (control bands and held_lt.txt) under the rules of <source run dir>/s<salt>_<arm> into
# $RUN_DIR/s<salt>_P (`held_only`); exits 1 if any cell failed.
if [ "${1:-}" = --held-only ]; then mode=P; a=$2; src=$(cygpath -u "$3"); srcarm=$4; shift 4; else mode=; a=$1; b=$2; shift 2; fi
root="$(cd "$(dirname "$0")/../.." && pwd)"
runs="$root/tools/runs/target/release/runs.exe"
[ -x "$runs" ] || { echo "streams_ab: $runs not built (cargo build --release in tools/runs)"; exit 1; }
# the environments the gate sets (`sweep_env`, `held_env`); `changed` skips their names
recipe="$root/scripts/gate/arm_env.sh"
. "$recipe"
# <ERE>: the held-out files whose band token matches, in band order (crates/church-bv/data/held_<band>.txt; the control
# bands, '[0-9]+', are HELD_BANDS in classes.rs; `lt` is held_lt.txt)
bands() { local b; for b in $(ls "$root/crates/church-bv/data" | sed -nE "s/^held_($1)\.txt\$/\1/p" | sort -n); do echo "$root/crates/church-bv/data/held_$b.txt"; done; }
held() { # <exe> <rules file> <arm dir> <label> <ERE> <rows file>: held-out M over the bands `bands <ERE>` lists, checked at once; per band `<label> <band> <laws> <free> <M>` to <arm dir>/<rows file>, the check's ABLATED and ENV lines to <arm dir>/held_lines.txt
  local m=0 hf band out line p f n e t="$3/held_out.${6%.txt}.$4"
  rm -rf "$t"; mkdir -p "$t"
  while read -r hf; do
    band=${hf##*held_}; band=${band%.txt}
    mapfile -t e < <(held_env "$(cygpath -w "$2")" "$(cygpath -w "$hf")")
    env "${e[@]}" "$1" rule-set-kernel-check < /dev/null > "$t/$band" 2>&1 &
  done < <(bands "$5")
  wait
  while read -r hf; do
    band=${hf##*held_}; band=${band%.txt}; out=$(cat "$t/$band")
    grep -E '^(ABLATED|ENV) ' <<< "$out" >> "$3/held_lines.txt"; line=$(grep '^CHECKED ' <<< "$out")
    [ -n "$line" ] || { echo "held: no CHECKED line for $2 band $band" >&2; rm -rf "$t"; echo x; return; }
    p=$(echo "$line" | sed -E 's/^CHECKED ([0-9]+) .*/\1/'); f=$(echo "$line" | sed -E 's/.*\(([0-9]+) with.*/\1/'); n=$(echo "$line" | sed -E 's/.*\), ([0-9]+) not proved.*/\1/')
    echo "$4 $band $((p + n)) $f $((p - f + n))" >> "$3/$6"; m=$((m + p - f + n))
  done < <(bands "$5")
  rm -rf "$t"; echo $m
}
table() { # <A|B> <exe>: the table alone's held-out check (no mined rules), the same in every arm of an exe, so checked
  # once per exe into $RUN_DIR/table_<A|B> (its held_bands.txt and held_lines.txt, and `failed` holding 0 or 1)
  local d="$RUN_DIR/table_$1"
  rm -rf "$d"; mkdir -p "$d"; : > "$d/no_rules.txt"
  [ "$(held "$2" "$d/no_rules.txt" "$d" none '[0-9]+' held_bands.txt)" = x ] && echo 1 > "$d/failed" || echo 0 > "$d/failed"
}
work() { # <dirs...>: their WORK lines summed per counter, `walk=<n> match=<n> op=<n>`; empty if none
  grep -rh '^WORK ' "$@" 2>/dev/null | awk '{for (i = 2; i <= NF; i++) {split($i, kv, "="); if (!(kv[1] in t)) o[++n] = kv[1]; t[kv[1]] += kv[2]}} END {for (i = 1; i <= n; i++) printf "%s%s=%.0f", (i > 1 ? " " : ""), o[i], t[o[i]]}'
}
# an arm's M and job CPU: <arm dir>
m() { cut -f4 "$1/cold_streams.tsv" 2>/dev/null | grep -E '^[0-9]+$' | awk '{s += $1} END {print s + 0}'; }
c() { grep -oE 'jobcpu=[0-9.]+' "$1/result.txt" | cut -d= -f2; }
# <arm dir> passed: its `failed` holds 0. An empty one (an arm stopped mid-write) is a failure: read as a pass, it once
# ended the tally's count early, and the last line read none failed
passed() { [ "$(cat "$1/failed" 2>/dev/null)" = 0 ]; }
# <salt>: its lines once both arms are done (an arm writes `failed` last; the second arm to finish prints, and the
# `mkdir` makes that one arm): the loops whose rules differ, then M, held-out M, job CPU and work of each arm, or which
# arm failed. Printed as each salt finishes, so a reader of the log (the ablations driver) can act before the gate ends.
salt_line() {
  local s=$1 d="$RUN_DIR/s$1" l f fa fb
  fa=$(cat "${d}_A/failed" 2>/dev/null); fb=$(cat "${d}_B/failed" 2>/dev/null)
  [ -n "$fa" ] && [ -n "$fb" ] && mkdir "$RUN_DIR/.s$s.line" 2>/dev/null || return 0
  for l in 1 2 3; do f="cold_streams_streams_${l}_none/rules.txt"; cmp -s "${d}_A/$f" "${d}_B/$f" || echo "salt $s loop $l: rules differ"; done
  [ "$fa$fb" = 00 ] || { echo "salt $s: failed (A $fa B $fb)"; return 0; }
  echo "salt $s: M A $(m "${d}_A") B $(m "${d}_B"); held A $(cat "${d}_A/held.txt") B $(cat "${d}_B/held.txt"); jobcpu A $(c "${d}_A") B $(c "${d}_B"); work A $(work "${d}_A") B $(work "${d}_B")"
}
# <exe>.env <arm dir>: the switches its ABLATE names that never took effect in the arm (no `ABLATED <name>` line, job.rs
# `Setup::ablated`): a misspelled, deleted or unreached switch would make B an unablated copy of A
untaken() {
  local v
  for v in $(sed -nE 's/^ *ABLATE *= *//p' "$1" 2>/dev/null | tr -d ' \r' | tr ',' ' '); do grep -rqsx "ABLATED $v" "$2" || echo "$v"; done
}
# <exe>.env <cache entry>: the first name the cached arm read from its environment (its ENV lines, job.rs `Setup::var`)
# whose value now differs, as `<name>=<then>, now <now>` or `<name> unset, now <now>`; empty when all agree. A value is
# the process's, else its .exe.env's (trimmed, names upper-cased, the first line for a name), as job.rs's merge_env reads
# them; a name bash cannot hold counts as changed. The names the gate sets itself (`sweep_env`, `held_env`) are skipped
changed() {
  local l n was now set
  set=" $({ sweep_env x x; held_env x x; } | sed 's/=.*//' | paste -sd' ') "
  while IFS= read -r l; do
    l=${l#ENV }
    if [[ $l =~ ^([^=\ ]+)=(.*)$ ]]; then n=${BASH_REMATCH[1]}; was="=${BASH_REMATCH[2]}"; else n=${l% unset}; was=" unset"; fi
    [[ $set = *" $n "* ]] && continue
    if ! [[ $n =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]; then now="=?"
    elif [ -n "${!n+x}" ]; then now="=${!n}"
    else
      now=$(cat "$1" 2>/dev/null | tr -d '\r' | awk -v n="$n" 'index($0, "=") {k = $0; sub(/=.*/, "", k); gsub(/^[ \t]+|[ \t]+$/, "", k)
        if (toupper(k) == n) {sub(/^[^=]*=/, ""); gsub(/^[ \t]+|[ \t]+$/, ""); print "=" $0; exit}}')
      now=${now:- unset}
    fi
    [ "$now" = "$was" ] || { echo "$n$was, now ${now#[= ]}"; return; }
  done < <(grep -rh '^ENV ' "$2" 2>/dev/null | tr -d '\r' | sort -u)
}
# <arm dir> <cache entry>: store a finished arm through a temporary copy, so a reader never sees half an arm. It
# replaces the entry (an arm rerun because its cached copy read another environment supersedes that copy). The copy is
# named by the storing arm's own pid ($$ is the script's, shared by the arms of one key in an A/A), and moved with
# `mv -T`: of two writers racing between the `rm` and the move, the first one's entry is kept, not nested into.
cache_put() {
  local t="$2.$BASHPID"
  mkdir -p "${2%/*}"; rm -rf "$t"
  cp -r "$1" "$t" && echo "$1" > "$t/from" && rm -rf "$2" && mv -T "$t" "$2" 2>/dev/null || rm -rf "$t"
}
# <salts...>: the last line, loops whose rules agree and arms that failed; status 1 if any did (an arm
# failed unless it `passed`)
tally() {
  local s x l f n=0 same=0 loops=0
  for s; do
    for x in A B; do passed "$RUN_DIR/s${s}_$x" || n=$((n + 1)); done
    for l in 1 2 3; do
      f="cold_streams_streams_${l}_none/rules.txt"
      cmp -s "$RUN_DIR/s${s}_A/$f" "$RUN_DIR/s${s}_B/$f" && same=$((same + 1))
      loops=$((loops + 1))
    done
  done
  echo "streams_ab: rules same in $same of $loops loops; $n of $(($# * 2)) arms failed"
  [ $n = 0 ]
}
held_only() { # <salt>: cell P, $a's held-out M under the rules of $src/s<salt>_$srcarm, no sweep and no table, into $RUN_DIR/s<salt>_P
  local s=$1 o="$RUN_DIR/s$1_P" l r v h=0 g=0 f=0
  rm -rf "$o"; mkdir -p "$o"
  passed "$src/s${s}_$srcarm" || f=1
  for l in 1 2 3; do
    r="$src/s${s}_$srcarm/cold_streams_streams_${l}_none/rules.txt"
    [ -f "$r" ] || { f=1; continue; }
    v=$(held "$a" "$r" "$o" $l '[0-9]+' held_bands.txt); [ "$v" = x ] && f=1 || h=$((h + v))
    v=$(held "$a" "$r" "$o" $l lt held_lt_bands.txt); [ "$v" = x ] && f=1 || g=$((g + v))
  done
  echo $h > "$o/held.txt"; echo $g > "$o/held_lt_total.txt"; echo $f > "$o/failed"
  echo "salt $s P: held $h; held_lt $g; failed $f"
}
arm() { # <salt> <A|B>: one arm into $RUN_DIR/s<salt>_<arm>, its sweep then its held-out M; $o/failed holds 1 if it failed
  local s=$1 arm=$2 exe o h g l v= f=0 c= long e hf
  [ $arm = A ] && exe=$a || exe=$b
  o="$RUN_DIR/s${s}_$arm"
  # ARM_CACHE=<dir>: an arm that ran without failing is kept under the hash of its exe, the exe's .exe.env, this
  # script, arm_env.sh, runs.exe and the held-out files (by name and content), and an arm with the same hash and salt is copied, not run, if the environment
  # it read is unchanged (`changed`): the gate's results repeat (counts to a few ppm, docs/tier-cycle/, "Work counts
  # as the gate's cost"). Off by default: an A/A of one exe would otherwise run once.
  # The exe by its long name (here and in the ABLATED check below): the .exe.env of a short (8.3) name like
  # B_COLL~1.EXE does not exist, so B hashed as A (the exe itself reads `<its canonical path>.env`).
  long=$(cygpath -u "$(cygpath -w -l "$exe")")
  if [ -n "${ARM_CACHE:-}" ]; then
    mapfile -t hf < <(bands '[0-9]+|lt')
    c="$(cygpath "$ARM_CACHE")/$({ cat "$long" "$long.env" "$0" "$recipe" "$runs" "${hf[@]}" 2>/dev/null; printf '%s\n' "${hf[@]##*/}"; } | sha256sum | cut -c1-16)/s$s"
    passed "$c" && v=$(changed "$long.env" "$c") && [ -n "$v" ] && echo "salt $s $arm: cached arm read $v"
    if passed "$c" && [ -z "$v" ]; then
      # through a temporary copy, so the other arm never sees this one's `failed` before the rest of it
      rm -rf "$o" "$o.$BASHPID"; cp -r "$c" "$o.$BASHPID" && mv -T "$o.$BASHPID" "$o"; echo "salt $s $arm: reused from $(cat "$o/from")"; salt_line $s; return
    fi
  fi
  mkdir -p "$o"; rm -f "$o/exit" "$o/failed" "$o/held_lines.txt" "$o/held_bands.txt" "$o/held_lt_bands.txt" "$o/held_lt_total.txt"
  mapfile -t e < <(sweep_env $s "$(cygpath -w "$o")")
  "$runs" run "$(cygpath -w "$o")" --max-mem-mb ${ARM_MB:-8192} -- "${e[@]}" "$exe" sweep < /dev/null > "$o/result.txt" 2>&1
  echo $? > "$o/exit"
  grep -q 'memcap=hit' "$o/result.txt" && echo "salt $s $arm: over ${ARM_MB:-8192} MB, stopped"
  echo "salt $s $arm: exit $(cat "$o/exit") $(tail -1 "$o/result.txt")"
  [ "$(cat "$o/exit")" = 0 ] && cut -f4 "$o/cold_streams.tsv" 2>/dev/null | grep -qE '^[0-9]+$' || f=1
  h=0
  for l in 1 2 3; do v=$(held "$exe" "$o/cold_streams_streams_${l}_none/rules.txt" "$o" $l '[0-9]+' held_bands.txt); [ "$v" = x ] && f=1 || h=$((h + v)); done
  # held_lt.txt apart, after the control bands (none: no rows, a total of 0)
  g=0; for l in 1 2 3; do v=$(held "$exe" "$o/cold_streams_streams_${l}_none/rules.txt" "$o" $l lt held_lt_bands.txt); [ "$v" = x ] && f=1 || g=$((g + v)); done; echo $g > "$o/held_lt_total.txt"
  # the table alone, checked once per exe (`table`)
  cat "$RUN_DIR/table_$arm/held_bands.txt" >> "$o/held_bands.txt" 2>/dev/null; cat "$RUN_DIR/table_$arm/held_lines.txt" >> "$o/held_lines.txt" 2>/dev/null
  [ "$(cat "$RUN_DIR/table_$arm/failed" 2>/dev/null)" = 0 ] || f=1
  echo $h > "$o/held.txt"
  grep -rqs '^WORK ' "$o" || f=1
  for v in $(untaken "$long.env" "$o"); do echo "salt $s $arm: ABLATE=$v never took effect"; f=1; done
  echo $f > "$o/failed"
  [ -n "$c" ] && [ $f = 0 ] && cache_put "$o" "$c"
  salt_line $s
}
# --held-only: the P cells alone, then exit
if [ "$mode" = P ]; then
  n=0; for s in "$@"; do held_only $s; [ "$(cat "$RUN_DIR/s${s}_P/failed")" = 0 ] || n=$((n + 1)); done
  echo "streams_ab: $n of $# P cells failed"; [ $n = 0 ]; exit
fi
# JOBS arms at a time (default 1: an arm's job CPU is then clean enough to compare, timed runs keep it); in the order A
# first on odd salts, B first on even ones
table A "$a" & table B "$b" & wait
for s in "$@"; do
  [ $((s % 2)) = 1 ] && order="A B" || order="B A"
  for x in $order; do
    while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-1}" ]; do wait -n; done
    arm $s $x &
  done
done
wait
for arm in A B; do
  # the arms that passed: a failed arm's files would count a salt it never finished
  d=(); for s in "$@"; do passed "$RUN_DIR/s${s}_$arm" && d+=("$RUN_DIR/s${s}_$arm"); done
  [ ${#d[@]} = 0 ] && { echo "total $arm: no arm passed"; echo "bands $arm: no arm passed"; continue; }
  m=0; h=0
  for a in "${d[@]}"; do
    m=$((m + $(m "$a"))); v=$(cat "$a/held.txt" 2>/dev/null); h=$((h + ${v:-0}))
  done
  memo=$(grep -rh '^CLASS_MEMO' "${d[@]}" 2>/dev/null | awk '{if ($2 > x) x = $2} END {print x + 0}')
  peak=$(grep -h -oE 'peakproc=[0-9]+' "${d[@]/%//result.txt}" 2>/dev/null | cut -d= -f2 | sort -n | tail -1)
  echo "total $arm: M $m; held $h; $(cat "${d[@]/%//result.txt}" | grep -oE '(wall|jobcpu)=[0-9.]+' | awk -F= '{t[$1]+=$2} END {printf "wall %.0f s, job cpu %.0f s", t["wall"], t["jobcpu"]}'); memo peak $memo terms; peakproc max $peak; work $(work "${d[@]}")"
  # per band, pooled over salts: the loops' free share and M per 1000 laws, then the table alone's
  echo "bands $arm: $(cat "${d[@]/%//held_bands.txt}" 2>/dev/null | awk '
    function r(a, b, fmt) { return b ? sprintf(fmt, a / b) : "-" }
    {k = ($1 == "none") ? "t" : "l"; if (!($2 in seen)) {seen[$2]; o[++n] = $2}; laws[k, $2] += $3; free[k, $2] += $4; m[k, $2] += $5}
    END {if (!n) {printf "no band lines"; exit}
      for (i = 1; i <= n; i++) {b = o[i]; printf "%s%s free %s table %s M %s table %s", (i > 1 ? "; " : ""), b,
        r(free["l", b], laws["l", b], "%.3f"), r(free["t", b], laws["t", b], "%.3f"), r(1000 * m["l", b], laws["l", b], "%.1f"), r(1000 * m["t", b], laws["t", b], "%.1f")}}' | sed 's/ 0\./ ./g')"
done
tally "$@"
