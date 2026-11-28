#!/bin/bash
# x1 (2026-11-27): the pool offers the words on top only. X0 (no env) against AD8 (main 29be459 at 800, cached from s1): a
# plain run mines as before the merge (rules same in 9 of 9 expected). XC (LT_ON_TOP=1) against MC (the merge's exe with
# LT_ON_TOP=1, cached from w1w2): lt on top unchanged. Counts only, JOBS=2. Usage: from the main checkout under run.ps1:
# ltpool.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"; T="$LOCALAPPDATA/cargo-targets/tatic-ltmain"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
cargo build --release -p church-bv -j 8 --target-dir "$T" > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in X0 XC; do cp -f "$T/release/church-bv.exe" "$X/$a.exe" || exit 1; done
: > "$X/X0.exe.env"; printf 'LT_ON_TOP=1\n' > "$X/XC.exe.env"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate AD8 X0 "$@"; gate MC XC "$@"
for c in X0 XC; do echo "$c: $(grep -h '^salt .*: M' "$base/$c.log" | tr '\n' ' ')"; grep -h '^total\|^streams_ab' "$base/$c.log"
  for f in "$base/$c"/s*_B/cold*/rules.txt; do echo "rules $(grep -c . "$f") lt $(grep -c 'lt(' "$f")"; done; done > "$base/summary.txt"
echo "$(for c in X0 XC; do printf '%s %s; ' $c "$(tail -1 "$base/$c.log")"; done)" > "$base/headline.txt"
exit $rc
