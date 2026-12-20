#!/bin/bash
# l1: record the typed family's golden, then check it (an A/A of the counts).
# Run as a scratch copy; the paths are this session's.
T=C:/Users/WINSTO~1/Documents/GitHub/tatic/.claude/worktrees/next-f
bash $T/docs/runs/2026-12-19/scripts/l_family.sh $T record || exit 1
bash $T/docs/runs/2026-12-19/scripts/l_family.sh $T
