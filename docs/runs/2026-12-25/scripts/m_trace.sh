#!/bin/bash
# The traced spin with the clock interrupt alone in the trace (patches/k_probe.patch, then patches/m_probe.patch; session item r3): builds the probe, then records zz_j_trace8 under a temporary xperfclock mode of the Samply task (flags PROC_THREAD+LOADER+CSWITCH+CLOCKINT; added to run-task.ps1 for this run and removed after) to $RUN_DIR/trace_m.etl, the steps to $RUN_DIR/j_steps.txt. Windows, release; run under the CPU lease.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-m"
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
cp "$EXE" "$RUN_DIR/probe.exe"
cd "$RUN_DIR" || exit 2
W=$(cygpath -w "$RUN_DIR")
powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Mode xperfclock -Exe "$W\probe.exe" -Out "$W\trace_m.etl" -ExeArgs zz_j_trace8,--nocapture > "$RUN_DIR/profile.log" 2>&1; rc=$?
[ -f j_steps.txt ] || find "$RUN_DIR" "$LOCALAPPDATA/samply-task" -name j_steps.txt -newer "$RUN_DIR/build.log" -exec cp {} "$RUN_DIR/" \; 2>/dev/null
grep -a "J trace" "$RUN_DIR/profile.log" | cut -c1-400 > "$RUN_DIR/headline.txt"
exit $rc
