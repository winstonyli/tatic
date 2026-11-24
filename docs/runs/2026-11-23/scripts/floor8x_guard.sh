#!/bin/bash
# k1: stop a run's child tree if free commit falls under 2 GB; exits when the run ends or after 8 h.
# Usage: floor8x_guard.sh <run id>   (k1 guarded 2026-11-23-floor8x-r2; m1 the ladder100 run)
J="$LOCALAPPDATA/claude-runs/tatic/$1/run.json"
CHILD=$(sed -n 's/.*child pid \([0-9]*\).*/\1/p' "$J")
[ -n "$CHILD" ] || { echo "no child pid in $J"; exit 1; }
end=$(( $(date +%s) + 8*3600 ))
min=999999
while ! grep -q '"end":  "' "$J" && [ $(date +%s) -lt $end ]; do
  mb=$(powershell -NoProfile -Command "[int]((Get-CimInstance Win32_OperatingSystem).FreeVirtualMemory/1KB)" < /dev/null | tr -d '\r')
  [ -n "$mb" ] && [ "$mb" -lt "$min" ] && min=$mb
  if [ -n "$mb" ] && [ "$mb" -lt 2048 ]; then
    echo "$(date +%T) free commit $mb MB: stopping child $CHILD"
    taskkill //T //F //PID $CHILD
    break
  fi
  sleep 20
done
echo "guard done; lowest free commit seen $min MB"
