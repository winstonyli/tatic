#!/bin/bash
# j1 (2026-11-28): a scoring's rule table as one rule over its worker's table for the round (`Rules::plus`) against main.
# O0 (no env) against X0 (x1's exe at 161880b, whose crates equal f126bf5's; cached arms): rules and work counts the same
# in 9 of 9 expected. OW against WC (X0's exe under w1's env LT_ON_TOP=1 LT_EXTRAS_N=728, run fresh: MW1's exe predates
# the words-on-top pool): the same where scoring is most of the mine. Counts only, JOBS=2. Usage: from the overlay
# worktree under run.ps1: ovgate.sh <salts...>
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"; T="$LOCALAPPDATA/cargo-targets/tatic-overlay"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
cargo build --release -p church-bv -j 8 --target-dir "$T" > "$RUN_DIR/build.log" 2>&1 || exit 1
for a in O0 OW; do cp -f "$T/release/church-bv.exe" "$X/$a.exe" || exit 1; done
cp -f "$X/X0.exe" "$X/WC.exe" || exit 1
: > "$X/O0.exe.env"; printf 'LT_ON_TOP=1\nLT_EXTRAS_N=728\n' > "$X/OW.exe.env"; cp -f "$X/OW.exe.env" "$X/WC.exe.env"
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
gate X0 O0 "$@"; gate WC OW "$@"
for c in O0 OW; do echo "$c:"; grep -h '^salt .*: M\|^total\|^streams_ab' "$base/$c.log"; done > "$base/summary.txt"
echo "$(for c in O0 OW; do printf '%s %s; ' $c "$(tail -1 "$base/$c.log")"; done)" > "$base/headline.txt"
exit $rc
