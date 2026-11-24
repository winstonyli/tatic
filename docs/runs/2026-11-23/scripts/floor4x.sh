#!/bin/bash
# b1 (2026-11-23): the count floor's discriminating arm, fresh slicing at 39600 extras (n about 2914 per mine, d about
# 5828), against R, with 2026-10-27-xgrid-exes' binaries (F9900h.exe copied as F39600h.exe, its .exe.env changed) and the
# gate at 8482070 from the worktree .claude/worktrees/xgrid (the exes read held-out files from that path), arm watchdog
# raised by ARM_MB. B=F39600hfix runs the build with the embeds fix (floor4x_build.sh), for the salt that hung.
# The worktree was removed after b1; to rerun, add it at 8482070 and apply the exes folder's xgrid.patch,
# docs/runs/2026-11-23/patches/floor4x-worktree.patch and (for the fix build) cherry-pick -n a5cb874 9c09edf; i1's
# F79200hfix also applies patches/floor8x-stack-floor.patch (main's 94ad5f4, ported). Build tools/runs there first
# (cargo build --release in tools/runs), or streams_ab stops at once.
# Removed again after m1 and o2 (2026-11-24): patches/ladder100-worktree.patch is the whole tree then, on 8482070.
# Usage: [B=<exe name>] floor4x.sh <salts...>
cd "$USERPROFILE/Documents/GitHub/tatic/.claude/worktrees/xgrid" || exit 2
E="$LOCALAPPDATA/claude-runs/tatic/2026-11-23-floor4x-exes"
export JOBS=${JOBS:-2} ARM_MB=${ARM_MB:-20480}
bash scripts/streams_ab.sh "$(cygpath -d "$E/R.exe")" "$(cygpath -d "$E/${B:-F39600h}.exe")" "$@"
