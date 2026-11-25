#!/bin/bash
# q1/q2 (2026-11-24): the held-out check alone (no mining) on the saved rules of run 2026-11-24-ladder100, per arm, salt,
# loop and band, so held-out M splits into its parts. R is the A side (the same rules in every arm folder); the nine arms
# are the B sides. One output per check, <arm>/s<salt>_l<loop>_<band>.txt, with the MACHINE, EXHAUSTED and NOTPROVED
# lines (CHK.exe: J100's tree plus a NOTPROVED print, docs/runs/2026-11-24/patches/chk-worktree.patch on 8482070; floor4x_build.sh CHK). Env as the gate's held_env; JOIN_VISIT set
# only when given (q2). Needs RUN_DIR (run.ps1) and the xgrid worktree's held files (8482070, see ladder100.sh).
# Usage: floor_parts.sh <exe> [join visit]   (ARMS="..." picks arms; P sets parallel checks, default 8; RULES_FROM=<dir>
# reads <dir>/<arm>/s<salt>_l<loop>.txt instead of the ladder's rules, as q3's ablations do through rules_ablate.sh)
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-24-ladder100"
export EXE="$1" JV="$2" L RUN_DIR RULES_FROM H="$USERPROFILE/Documents/GitHub/tatic/.claude/worktrees/xgrid/tests/church_bv"
[ -f "$H/held_11.txt" ] || { echo "no held files in $H"; exit 2; }
one() { # <arm> <salt> <loop> <band>
  local src=$1 side=B; [ $1 = R ] && { src=S1650; side=A; }
  local rules="$L/$src/s${2}_$side/cold_streams_streams_${3}_none/rules.txt"
  [ -n "$RULES_FROM" ] && rules="$RULES_FROM/$1/s${2}_l${3}.txt"
  mkdir -p "$RUN_DIR/$1"
  env MACHINE_STATE=0 CHECK_FAST=1 ${JV:+JOIN_VISIT=$JV} CHECK_RULES="$(cygpath -w "$rules")" \
    CHECK_LAWFILE="$(cygpath -w "$H/held_$4.txt")" "$EXE" rule_set_kernel_check --ignored --nocapture \
    < /dev/null > "$RUN_DIR/$1/s${2}_l${3}_$4.txt" 2>&1
  grep -q '^CHECKED ' "$RUN_DIR/$1/s${2}_l${3}_$4.txt" || echo "FAILED $*"
}
export -f one
for a in ${ARMS:-R S1650 S3300 F4950h S4950 F4950 F9900h S9900 F39600h F79200h}; do
  for s in 1 2 3; do for l in 1 2 3; do for b in 11 13 15 17; do echo "$a $s $l $b"; done; done; done
done | xargs -P "${P:-8}" -L 1 bash -c 'one "$@"' _
n=$(grep -l '^CHECKED ' "$RUN_DIR"/*/s*_l*_*.txt | wc -l)
echo "floor_parts: $n checks with a CHECKED line${JV:+ at JOIN_VISIT $JV}" | tee "$RUN_DIR/headline.txt"
