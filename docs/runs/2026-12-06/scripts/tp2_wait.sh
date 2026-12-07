#!/bin/bash
# tp2_wait.sh (2026-12-06, y1: time the sweep's threads spend blocked): one xperf kernel trace (context switches) of one cold sweep at
# salt 1 as a gate arm runs it, then the church-bv context-switch lines into $RUN_DIR/W/cs.txt for tp2_wait.py.
# Usage: tp2_wait.sh (inside run.ps1 -Kind profile; needs docs/runs/2026-12-03/scripts/tp_build.sh's exe)
root="$(git rev-parse --show-toplevel)"; T="$LOCALAPPDATA/cargo-targets/tatic-tp/sweep"; d="$RUN_DIR/W"
. "$root/scripts/gate/arm_env.sh"
mkdir -p "$d" && cp "$T/church-bv.exe" "$d/" || exit 1
sweep_env 1 "$(cygpath -w "$d/out")" > "$d/church-bv.exe.env"
echo "traced at $(git -C "$root" rev-parse --short HEAD)$(git -C "$root" diff --quiet HEAD -- crates || echo -dirty)" | tee "$RUN_DIR/built.txt"
powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Mode xperf -Exe "$(cygpath -w "$d/church-bv.exe")" -Out "$(cygpath -w "$d/x.etl")" -ExeArgs sweep -TimeoutSec 3600 < /dev/null > "$d/xperf.txt" 2>&1 || exit 1
cd "$d" && "/c/Program Files (x86)/Windows Kits/10/Windows Performance Toolkit/xperf.exe" -i x.etl -a dumper 2> dump_err.txt | grep -a -E '^ *(CSwitch|P-Start|P-End|T-Start|T-End),' | grep -a 'church-bv.exe' > cs.txt
ls -l x.etl cs.txt; python -P "$root/docs/runs/2026-12-06/scripts/tp2_wait.py" "$(cygpath -w "$d/cs.txt")" < /dev/null | tee "$d/wait.txt" | head -1 > "$RUN_DIR/headline.txt"
