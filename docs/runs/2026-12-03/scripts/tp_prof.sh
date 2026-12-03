#!/bin/bash
# tp_prof.sh (2026-12-03, cleanup throughput survey TP): one samply profile of one cold sweep at salt 1 as a gate arm runs it (the
# env of scripts/gate/arm_env.sh#sweep_env, in <exe>.env since profile.ps1 passes none), then prof_dump.py's tables into $RUN_DIR/C.
# Usage: tp_prof.sh (inside run.ps1 -Kind profile; needs tp_build.sh's exe)
root="$(git rev-parse --show-toplevel)"; T="$LOCALAPPDATA/cargo-targets/tatic-tp/sweep"; d="$RUN_DIR/C"
. "$root/scripts/gate/arm_env.sh"
mkdir -p "$d" && cp "$T/church-bv.exe" "$T/church_bv.pdb" "$d/" || exit 1
sweep_env 1 "$(cygpath -w "$d/out")" > "$d/church-bv.exe.env"
echo "profiled at $(git -C "$root" rev-parse --short HEAD)$(git -C "$root" diff --quiet HEAD -- crates || echo -dirty); env: $(tr '\n' ' ' < "$d/church-bv.exe.env")" | tee "$RUN_DIR/built.txt"
powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Exe "$(cygpath -w "$d/church-bv.exe")" -Out "$(cygpath -w "$d/pcs.json.gz")" -ExeArgs sweep -TimeoutSec 3600 < /dev/null > "$d/samply.txt" 2>&1 || exit 1
python -P "$root/docs/runs/2026-11-25/scripts/prof_dump.py" "$(cygpath -w "$d")" "$(cygpath -w "$d/church-bv.exe")" < /dev/null > "$d/named_out.txt" 2>&1 || exit 1
echo "C $(head -1 "$d/named_out.txt")" | tee "$RUN_DIR/headline.txt"
