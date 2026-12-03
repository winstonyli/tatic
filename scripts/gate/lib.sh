# lib.sh, sourced by streams_ab.sh, ablations.sh, arm_row.sh and test_gate.sh: the gate's functions that more than one of
# them reads or tests, so no test pulls a function out of a script with sed. The arm cache key of streams_ab.sh hashes
# this file (`cache_put`, `changed` and `passed` decide what a cached arm is). `changed` needs sweep_env and held_env
# (arm_env.sh) sourced first. Two parts: the arm's files (`passed`, `untaken`, `changed`, `cache_put`, `tally`), then the
# readers of the gate's "salt N: ..." line, whose writer is `salt_line` in streams_ab.sh (`salt_rows`, which holds the
# line's format, and its views `cols`, `wcols`, `parsed`, `armfields`): the format is read here and nowhere else.
# <arm dir> passed: its `failed` holds 0. An empty one (an arm stopped mid-write) is a failure: read as a pass, it once
# ended the tally's count early, and the last line read none failed
passed() { [ "$(cat "$1/failed" 2>/dev/null)" = 0 ]; }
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
# The salt line, `salt_line`'s format in streams_ab.sh, is described here once, as SALT_RE:
#   salt N: M A m B m; held A h B h; jobcpu A c B c; work A <counters> B <counters>
# (`m` and `c` numbers, `h` a number or `x` for an arm that did not finish; the work part is optional, as a line that
# printed none). `salt_rows` matches it and prints one row per salt line, `|`-separated: salt, mA, mB, hA, hB, cA, cB,
# and, when the line has a work part, the A and B counters as printed (`name=n name=n ...`, empty when an arm printed
# none). A line that does not match prints nothing. `cols`, `wcols` and `armfields` are views of those rows; a bash regex,
# not sed's, which stops at nine groups.
SALT_W='[a-z_0-9]+=[0-9]+( [a-z_0-9]+=[0-9]+)*' # an arm's counters: `name=n` words, so text after B's is not read as one
SALT_RE="^salt ([0-9]+): M A ([0-9]+) B ([0-9]+); held A ([0-9x]+) B ([0-9x]+); jobcpu A ([0-9.]+) B ([0-9.]+)(; work A ($SALT_W)? B ($SALT_W)?)?(.*)\$"
salt_rows() {
  local l r
  while IFS= read -r l || [ -n "$l" ]; do
    [[ $l =~ $SALT_RE ]] || continue
    r=("${BASH_REMATCH[@]:1:7}")
    printf '%s|%s|%s|%s|%s|%s|%s' "${r[@]}"
    [ -n "${BASH_REMATCH[8]}" ] && printf '|%s|%s' "${BASH_REMATCH[9]}" "${BASH_REMATCH[11]}"
    echo
  done < <(cat "$@")
}
# columns of each salt line: salt mA mB hA hB cA cB
cols() { salt_rows "$@" | awk -F'|' '{print $1, $2, $3, $4, $5, $6, $7}'; }
# per salt line, one row per counter, paired by name: salt name A B. A counter on one side only reads as 0 on the other
# when it is 0 where it is printed (an arm built before a counter was dropped, as `interp` on 2026-11-14), and as `x`
# otherwise, which `parsed` refuses
wcols() { salt_rows "$@" | awk -F'|' 'NF == 9 {
    split("", a); split("", b); k = 0
    na = split($8, x, " "); for (i = 1; i <= na; i++) {split(x[i], p, "="); a[p[1]] = p[2]; o[++k] = p[1]}
    nb = split($9, y, " "); for (i = 1; i <= nb; i++) {split(y[i], q, "="); b[q[1]] = q[2]; if (!(q[1] in a)) o[++k] = q[1]}
    for (i = 1; i <= k; i++) {c = o[i]; va = (c in a) ? a[c] : (b[c] == "0" ? 0 : "x"); vb = (c in b) ? b[c] : (a[c] == "0" ? 0 : "x"); print $1, c, va, vb}}'; }
# every salt line parses, in cols and in wcols with an A and a B count per counter: a line either drops would leave its
# salt out of the verdict, and a counter missing on one side would read as a change of 100%
parsed() {
  local n; n=$(cat "$@" | grep -c '^salt ')
  [ "$(cols "$@" | wc -l)" = "$n" ] || return 1
  wcols "$@" | awk -v n="$n" 'NF != 4 || $3 !~ /^[0-9]+$/ || $4 !~ /^[0-9]+$/ {bad = 1} {s[$1]} END {for (k in s) m++; exit bad || m != n}'
}
# <A|B> <salt line>: one arm's `M held jobcpu walk match op` from the line, as arm_row.sh's `row` reads it: the counters by
# name, so an `interp=0` before them is no matter (dropped, 2026-11-14). A line that does not match, lacks one of the
# three counters or has a non-number for this arm's M or held prints nothing and returns 1
armfields() {
  salt_rows <<< "$2" | awk -F'|' -v arm=$1 'NF == 9 {
    i = (arm == "A") ? 2 : 3; h = (arm == "A") ? 4 : 5; c = (arm == "A") ? 6 : 7; split($(i + 6), x, " ")
    for (j in x) {split(x[j], p, "="); w[p[1]] = p[2]}
    if ($h ~ /^[0-9]+$/ && w["walk"] ~ /^[0-9]+$/ && w["match"] ~ /^[0-9]+$/ && w["op"] ~ /^[0-9]+$/) {print $i, $h, $c, w["walk"], w["match"], w["op"]; ok = 1}}
    END {exit !ok}'
}
