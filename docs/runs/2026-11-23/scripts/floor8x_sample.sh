#!/bin/bash
# l1 (2026-11-23): a 30 s system-wide xperf sample (profile.ps1 -Mode xperf, sampled stacks) taken while the floor8x arm
# runs, so its lanes' stacks are profiled in place with no second arm (free commit was 4 GB). The traced exe is a copy
# of ping.exe that only waits; the arm's processes are picked from the trace afterwards. Needs RUN_DIR (run.ps1).
cp -f /c/Windows/System32/ping.exe "$RUN_DIR/wait.exe" || exit 1
powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Mode xperf -Exe "$(cygpath -w "$RUN_DIR/wait.exe")" \
  -Out "$(cygpath -w "$RUN_DIR/s.etl")" -ExeArgs -n,31,127.0.0.1 < /dev/null | tail -n 3
ls -la "$RUN_DIR/s.etl"
