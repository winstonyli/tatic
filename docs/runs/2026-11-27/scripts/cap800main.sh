#!/bin/bash
# q1 q2 (2026-11-27): does p1's control gain come from the bigger cap alone, and does o1 repeat n1? q1: A (cached from j1)
# against A8: main with the `RULEMINER_CANDIDATES` knob at 800, `lt` not served; set beside p1's C3 (lt on top, 800). q2: C2
# (n1, cached) against C4 (ltminer ac05c62, the cap per group of words on top), which should repeat C2's counts. EXTRAS_N
# 5828 throughout; whether the loops' rules agree is the gate's own line (a cached arm keeps no rules.txt). Usage: from the ltminer worktree root under run.ps1, MAIN=<main checkout>: cap800main.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"; T="$LOCALAPPDATA/cargo-targets/tatic-ltmain"
(cd "$MAIN" && git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
(cd "$MAIN" && CARGO_TARGET_DIR="$T" cargo build --release -p church-bv -j 8) > "$RUN_DIR/build.log" 2>&1 || exit 1
cp -f "$T/release/church-bv.exe" "$X/A8.exe" || exit 1
printf 'EXTRAS_N=5828\nRULEMINER_CANDIDATES=800\n' > "$X/A8.exe.env"
md5sum "$X"/A1.exe "$X"/A8.exe "$X"/C2.exe "$X"/C4.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=1 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate A1 A8 "$@"; gate C2 C4 "$@"
for c in A8 C4; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt | awk '{s+=$1} END {print s}')"; grep -h '^total' "$base/$c.log"
  grep -rh 'applicable candidates' "$base/$c"/s*_B --include='mine_*.log' | sort | uniq -c | head -12
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "A8 $(tail -1 "$base/A8.log"); C4 $(tail -1 "$base/C4.log")" > "$base/headline.txt"
exit $rc
