#!/bin/bash
# g2: samply profiles of the tax build at TAXMODE 0 on m2 and held13 (exe copies with their .env in $RUN_DIR, since the Samply task passes no env), then ctax_prof.py's instantiation share for each. Usage: ctax_prof.sh (inside run.ps1 -Kind profile), after CARGO_PROFILE_RELEASE_DEBUG=true ctax_build.sh
set -u
src="$LOCALAPPDATA/cargo-targets/tatic-ctax/release"
in="$(cygpath -w "/c/Users/Winston Li/Documents/GitHub/tatic/docs/runs/2026-11-07/m2-inputs")"
R="$(cygpath -w "$LOCALAPPDATA/claude-runs/tatic/2026-11-22-ltf-gate/s1_A/cold_streams_streams_3_none/rules.txt")"
H="$(cygpath -w "/c/Users/Winston Li/Documents/GitHub/tatic/crates/church-bv/data/held_13.txt")"
here="$(dirname "$0")"
for w in ${1:-m2 held13}; do
  d="$RUN_DIR/$w"; mkdir -p "$d"; cp -f "$src/church-bv.exe" "$src/church_bv.pdb" "$d/"
  if [ "$w" = m2 ]; then printf 'TAXMODE=0\nCHECK_FAMILY=cmp3d\nCHECK_RULES=%s\nCHECK_LAWFILE=%s\n' "$in\rules.txt" "$in\laws_serve_100.txt" > "$d/church-bv.exe.env"
  else printf 'TAXMODE=0\nCHECK_RULES=%s\nCHECK_LAWFILE=%s\n' "$R" "$H" > "$d/church-bv.exe.env"; fi
  powershell -NoProfile -File "$USERPROFILE/.claude/samply/profile.ps1" -Exe "$(cygpath -w "$d/church-bv.exe")" -Out "$(cygpath -w "$d/pcs.json.gz")" -ExeArgs proof-cost-split > "$d/samply.log" 2>&1 || { echo "profile failed: $w"; tail -20 "$d/samply.log"; exit 1; }
  grep -E "tax:|not-proved" "$d/samply.log"
  echo "== $w"; python -P "$here/ctax_prof.py" "$d" "$(cygpath -w "$d/church-bv.exe")" < /dev/null
done
