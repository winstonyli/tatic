#!/bin/bash
# m1 (2026-11-24): the count-floor ladder rerun with the mines' join budget at 100 (main's 448782f, ported as
# patches/ladder100-mine-join-visit.patch), one exe (J100.exe from floor4x_build.sh, worktree as in floor4x.sh plus that
# patch) copied once per arm with the 2026-10-27 arm's .exe.env (and the 2026-11-23 39600 and 79200 arms). First a check
# arm, S1650 at MINE_JOIN_VISIT=1000, which should give xgrid-s1650's salt-1 held-out M exactly. Each arm runs
# streams_ab.sh against R.exe on the given salts into $RUN_DIR/<arm>, with R's arms reused through a run-private
# ARM_CACHE. Prints "ARM <name> held <B's held-out M> jobcpu <B's job CPU>" per arm. Needs RUN_DIR (run.ps1).
# Usage: ladder100.sh <salts...>   (ARMS="..." picks arms; default all, cheapest first; an arm named <arm>@<n> runs
# that arm at MINE_JOIN_VISIT=n, as o2 ran F9900h@30)
# The worktree was removed after o2 (2026-11-24); to rerun, `git worktree add --detach .claude/worktrees/xgrid 8482070`,
# apply docs/runs/2026-11-23/patches/ladder100-worktree.patch (the whole tree), build tools/runs, then J100 (floor4x_build.sh).
cd "$USERPROFILE/Documents/GitHub/tatic/.claude/worktrees/xgrid" || exit 2
X="$LOCALAPPDATA/claude-runs/tatic/2026-10-27-xgrid-exes"
E="$LOCALAPPDATA/claude-runs/tatic/2026-11-23-floor4x-exes"
L="$LOCALAPPDATA/claude-runs/tatic/2026-11-24-ladder100-exes"
mkdir -p "$L"
export JOBS=1 ARM_MB=${ARM_MB:-14336} ARM_CACHE="$(cygpath -w "$RUN_DIR/arm-cache")"
envof() { # <arm>: the arm's .exe.env as the 2026-10-27 or 2026-11-23 grid ran it
  case $1 in
    *@*) envof ${1%@*}; echo "MINE_JOIN_VISIT=${1#*@}" ;;
    check) printf 'PROBE_EXTRAS=1650\nMINE_JOIN_VISIT=1000\n' ;;
    F39600h) cat "$E/F39600hfix.exe.env" ;;
    F79200h) cat "$E/F79200hfix.exe.env" ;;
    *) cat "$X/$1.exe.env" ;;
  esac
}
for a in ${ARMS:-check S1650 S3300 F4950h S4950 F4950 F9900h S9900 F39600h F79200h}; do
  cp -f "$E/J100.exe" "$L/$a.exe" && envof $a | tr -d '\r' > "$L/$a.exe.env" || exit 1
  salts="$*"; [ $a = check ] && salts=1
  mkdir -p "$RUN_DIR/$a"
  RUN_DIR="$RUN_DIR/$a" bash scripts/streams_ab.sh "$(cygpath -d "$E/R.exe")" "$(cygpath -d "$L/$a.exe")" $salts > "$RUN_DIR/$a/out.log" 2>&1
  t=$(grep '^total B:' "$RUN_DIR/$a/out.log")
  echo "ARM $a held $(echo "$t" | sed -n 's/.*held \([0-9]*\);.*/\1/p') jobcpu $(echo "$t" | sed -n 's/.*job cpu \([0-9]*\) s.*/\1/p') salts $salts" | tee -a "$RUN_DIR/ladder.txt"
  grep '^salt [0-9]*: M' "$RUN_DIR/$a/out.log" | sed "s/^/  $a /"
done
echo "ladder100: $(grep -h '^ARM' "$RUN_DIR"/ladder.txt 2>/dev/null | awk '{printf "%s %s; ", $2, $4}')" > "$RUN_DIR/headline.txt"
