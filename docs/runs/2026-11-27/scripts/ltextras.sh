#!/bin/bash
# w1 w2 (2026-11-27): main after the ltminer merge (v1), at main's default extras (319) and cap (800). M0 (no env) against
# AD8 (main 29be459 at 800, cached from s1): the merge keeps lt-free runs (rules same in 9 of 9 expected). MC (LT_ON_TOP=1)
# against CD8 (C4's exe, cached from u1): the merge repeats C4. w2: MW2 (LT_ON_TOP=1, RULEMINER_TOP_CANDIDATES=0: lt laws
# served, no lt candidate scored) against AD8. w1: MW1 (LT_ON_TOP=1, LT_EXTRAS_N=728, 5828's lt share) against AD8.
# Counts only, JOBS=2. Usage: from the main checkout under run.ps1: ltextras.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"; T="$LOCALAPPDATA/cargo-targets/tatic-ltmain"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
cargo build --release -p church-bv -j 8 --target-dir "$T" > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in M0 MC MW2 MW1; do cp -f "$T/release/church-bv.exe" "$X/$a.exe" || exit 1; done
: > "$X/M0.exe.env"; printf 'LT_ON_TOP=1\n' > "$X/MC.exe.env"
printf 'LT_ON_TOP=1\nRULEMINER_TOP_CANDIDATES=0\n' > "$X/MW2.exe.env"; printf 'LT_ON_TOP=1\nLT_EXTRAS_N=728\n' > "$X/MW1.exe.env"
md5sum "$X"/AD8.exe "$X"/CD8.exe "$X"/M0.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate AD8 M0 "$@"; gate CD8 MC "$@"; gate AD8 MW2 "$@"; gate AD8 MW1 "$@"
for c in M0 MC MW2 MW1; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt 2>/dev/null | awk '{s+=$1} END {print s}')"; grep -h '^total\|^streams_ab' "$base/$c.log"
  grep -rh 'applicable candidates' "$base/$c"/s*_B --include='mine_*.log' | sort | uniq -c | sort -rn | head -4
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "$(for c in M0 MC MW2 MW1; do printf '%s %s; ' $c "$(tail -1 "$base/$c.log")"; done)" > "$base/headline.txt"
exit $rc
