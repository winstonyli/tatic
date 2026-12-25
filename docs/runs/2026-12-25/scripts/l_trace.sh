#!/bin/bash
# The traced spin again with the clock interrupt, IPIs and timers in the trace (patches/k_probe.patch; session item q2): builds the probe, then records zz_j_trace8 under the Samply task's xperfquiet mode (profile.ps1) to $RUN_DIR/trace_l.etl, the steps to $RUN_DIR/j_steps.txt. Windows, release; run under the CPU lease.
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-k"
cargo test -j 6 -p tatic --lib --no-run --release 2> "$RUN_DIR/build.log"
EXE=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*\))/\1/p' "$RUN_DIR/build.log" | tr '\' '/')
[ -x "$EXE" ] || { grep -a "^error" -A 12 "$RUN_DIR/build.log" | head -60 >&2; echo "no exe" > "$RUN_DIR/headline.txt"; exit 2; }
cp "$EXE" "$RUN_DIR/probe.exe"
cd "$RUN_DIR" || exit 2
W=$(cygpath -w "$RUN_DIR")
powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Mode xperfquiet -Exe "$W\probe.exe" -Out "$W\trace_l.etl" -ExeArgs zz_j_trace8,--nocapture > "$RUN_DIR/profile.log" 2>&1; rc=$?
[ -f j_steps.txt ] || find "$RUN_DIR" "$LOCALAPPDATA/samply-task" -name j_steps.txt -newer "$RUN_DIR/build.log" -exec cp {} "$RUN_DIR/" \; 2>/dev/null
grep -a "J trace" "$RUN_DIR/profile.log" | cut -c1-400 > "$RUN_DIR/headline.txt"
exit $rc
