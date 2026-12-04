#!/bin/bash
# wc_wait.sh RUNID DEADLINE_SECONDS: exits when the run.json "end" is no longer null, or at the deadline (copy of wb_wait.sh).
J="$LOCALAPPDATA/claude-runs/tatic/$1/run.json"; D=$(( $(date +%s) + $2 ))
while [ "$(date +%s)" -lt "$D" ]; do
  if ! grep -q '"end":  null' "$J" 2>/dev/null; then grep -E '"(end|exit|headline|peak_commit_mb)"' "$J"; exit 0; fi
  powershell -NoProfile -Command "Wait-Event -Timeout 10" >/dev/null 2>&1
done
echo "deadline reached"; exit 1
