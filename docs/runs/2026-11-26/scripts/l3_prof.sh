#!/bin/bash
# y2 (2026-11-26): a samply profile of one salt-1 sweep (default lanes, as p1's m1_prof.sh) at the l3 worktree's HEAD
# (5903b02: l3 and x2), built at the sweep profile with line tables, then prof_dump.py's counts into $RUN_DIR/C; compare
# with p1's arm B (run 2026-11-25-m1-prof) for what is left of tree_proof's check and build.
# Usage: l3_prof.sh <l3 worktree> (inside run.ps1 -Kind profile)
wt="$1"; T="$LOCALAPPDATA/cargo-targets/tatic-lag"; py="$wt/docs/runs/2026-11-25/scripts/prof_dump.py"; d="$RUN_DIR/C"
(cd "$wt" && CARGO_PROFILE_SWEEP_DEBUG=line-tables-only CARGO_TARGET_DIR="$T" cargo build --profile sweep -j 8 -p church-bv &&
  mkdir -p "$d" && cp "$T/sweep/church-bv.exe" "$T/sweep/church_bv.pdb" "$d/" &&
  echo "built C at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)" | tee -a "$RUN_DIR/built.txt") || exit 1
printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$d/out")" > "$d/church-bv.exe.env"
powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Exe "$(cygpath -w "$d/church-bv.exe")" -Out "$(cygpath -w "$d/pcs.json.gz")" -ExeArgs sweep < /dev/null > "$d/samply.txt" 2>&1 || exit 1
python -P "$py" "$(cygpath -w "$d")" "$(cygpath -w "$d/church-bv.exe")" < /dev/null > "$d/named_out.txt" 2>&1 || exit 1
echo "C $(head -1 "$d/named_out.txt")" | tee -a "$RUN_DIR/headline.txt"
