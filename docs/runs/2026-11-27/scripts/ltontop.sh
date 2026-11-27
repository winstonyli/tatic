#!/bin/bash
# j1 (2026-11-27): the c1 floor test with lt served on top of A's laws. At EXTRAS_N 5828 (c1's E1), salts 1-3: A (c1's
# main exe) against C0 (ltminer 806d44a, LT_ON_TOP unset: the lt pool alone) and C1 (the same exe, LT_ON_TOP=1). The
# second gate reuses A from the first through ARM_CACHE. Usage: run from the ltminer worktree root under run.ps1: ltontop.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"
CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ltminer" cargo build --release -p church-bv -j 8 > "$RUN_DIR/build.log" 2>&1 || exit 1
cp -f "$LOCALAPPDATA/cargo-targets/tatic-ltminer/release/church-bv.exe" "$X/C0.exe" && cp -f "$X/C0.exe" "$X/C1.exe" || exit 1
printf 'EXTRAS_N=5828\n' > "$X/C0.exe.env"; printf 'EXTRAS_N=5828\nLT_ON_TOP=1\n' > "$X/C1.exe.env"
md5sum "$X"/A1.exe "$X"/C0.exe > "$RUN_DIR/exes.md5"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$base/cache")"
for c in C0 C1; do
  mkdir -p "$base/$c"
  RUN_DIR="$base/$c" JOBS=1 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/A1.exe")" "$(cygpath -d "$X/$c.exe")" "$@" > "$base/$c.log" 2>&1 || rc=1
done
for c in C0 C1; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ') lt A $(cat "$base/$c"/s*_A/held_lt_total.txt | awk '{s+=$1} END {print s}') B $(cat "$base/$c"/s*_B/held_lt_total.txt | awk '{s+=$1} END {print s}')"; grep -h '^total' "$base/$c.log"; done > "$base/summary.txt"
grep -h 'ENV LT_ON_TOP' -r "$base/C1" 2>/dev/null | sort | uniq -c | head -3 >> "$base/summary.txt"
echo "C0 $(tail -1 "$base/C0.log"); C1 $(tail -1 "$base/C1.log")" > "$base/headline.txt"
exit $rc
