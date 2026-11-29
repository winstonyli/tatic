#!/bin/bash
# m3 (2026-11-28): where the scoring cap's walk savings go. N = main at 21623f5 (cap 50, the icn worktree) against C (cap 100,
# j1-icmine): build N and run it once, count C N N C, then profile both (C's samply trace reused from j1-icmine-prof2).
# Usage under run.ps1: icmine_m3.sh
s="$(dirname "$0")/icmine.sh"; p="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-j1-icmine-prof2"
ARMS="N:icn" bash "$s" build && bash "$s" count CNNC && ARMS="C:icctl N:icn" bash "$s" prof "$p"
