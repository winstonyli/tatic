#!/bin/bash
# p1 (2026-11-25): samply profiles of one salt-1 sweep (default lanes, as f2's 2026-11-25-lag-prof) at A = 5bdbe67 (n1,
# before m1) and B = 2fc61ca (m1), both built at the sweep profile with line tables in the lag worktree (A by checking
# out m1's two files at 5bdbe67, then restoring them); then prof_dump.py's counts per arm into $RUN_DIR/<arm>.
# Usage: m1_prof.sh <lag worktree> (inside run.ps1 -Kind profile)
lag="$1"; T="$LOCALAPPDATA/cargo-targets/tatic-lag"; here="$(cd "$(dirname "$0")" && pwd)"
build() { # <arm>
  (cd "$lag" && CARGO_PROFILE_SWEEP_DEBUG=line-tables-only CARGO_TARGET_DIR="$T" cargo build --profile sweep -j 8 -p church-bv &&
    mkdir -p "$RUN_DIR/$1" && cp "$T/sweep/church-bv.exe" "$T/sweep/church_bv.pdb" "$RUN_DIR/$1/" &&
    echo "built $1 at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)" | tee -a "$RUN_DIR/built.txt")
}
files="crates/church-bv/src/machine.rs crates/tatic-wasm/src/encoding/tables.rs"
build B || exit 1
(cd "$lag" && git checkout 5bdbe67 -- $files) || exit 1
build A; rc=$?
(cd "$lag" && git checkout HEAD -- $files) || exit 1
[ $rc = 0 ] || exit 1
for arm in A B; do
  d="$RUN_DIR/$arm"
  printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$d/out")" > "$d/church-bv.exe.env"
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Exe "$(cygpath -w "$d/church-bv.exe")" -Out "$(cygpath -w "$d/pcs.json.gz")" -ExeArgs sweep < /dev/null > "$d/samply.txt" 2>&1 || exit 1
  python -P "$here/prof_dump.py" "$(cygpath -w "$d")" "$(cygpath -w "$d/church-bv.exe")" < /dev/null > "$d/named_out.txt" 2>&1 || exit 1
  echo "$arm $(head -1 "$d/named_out.txt")" | tee -a "$RUN_DIR/headline.txt"
done
