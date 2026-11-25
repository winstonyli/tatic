#!/bin/bash
# v2 (2026-11-24): the count floor's comparison rerun on the new base, t1's one spelling of not (8130fd6, ported) and
# r1's held-out check at a join budget of 20000 (bed8283), the mines kept at 100: RF.exe (floor4x_build.sh RF, the
# worktree in floor4x.sh with patches/refloor-worktree.patch, the whole tree) copied as RR (empty env) and RF79200
# (F79200hfix's env), each with JOIN_VISIT=20000. Compare with ladder100's R and F79200h at check budget 1000.
# Usage: refloor.sh <salts...>   (needs RUN_DIR, from run.ps1)
cd "$USERPROFILE/Documents/GitHub/tatic/.claude/worktrees/xgrid" || exit 2
E="$LOCALAPPDATA/claude-runs/tatic/2026-11-23-floor4x-exes"
V="$LOCALAPPDATA/claude-runs/tatic/2026-11-24-v2-exes"
mkdir -p "$V"
cp -f "$E/RF.exe" "$V/RR.exe" && printf 'JOIN_VISIT=20000\n' > "$V/RR.exe.env" || exit 1
cp -f "$E/RF.exe" "$V/RF79200.exe" && { tr -d '\r' < "$E/F79200hfix.exe.env"; echo JOIN_VISIT=20000; } > "$V/RF79200.exe.env" || exit 1
export JOBS=${JOBS:-2} ARM_MB=${ARM_MB:-20480}
exec bash scripts/streams_ab.sh "$(cygpath -d "$V/RR.exe")" "$(cygpath -d "$V/RF79200.exe")" "$@"
