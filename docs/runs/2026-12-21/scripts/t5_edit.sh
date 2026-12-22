#!/bin/bash
# t5: apply the probe edits (k_ed.py then q5_ed.py) to the worktree given as $1 (spike patch already applied).
T="$1"
cd "$T" || exit 2
python -P docs/runs/2026-12-21/scripts/k_ed.py "$T" < /dev/null || exit 2
python -P docs/runs/2026-12-21/scripts/q5_ed.py "$T" docs/runs/2026-12-21/q5_block.rs.txt < /dev/null || exit 2
echo edited
