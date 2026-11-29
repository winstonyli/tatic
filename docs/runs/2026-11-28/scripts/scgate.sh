#!/bin/bash
# i1 (2026-11-28): a lower join visit cap for scoring alone (RULEMINER_SCORE_VISIT; the round's evaluation and the winners'
# proofs keep JOIN_VISIT 100) against main, on held-out M and loop M. No env: S100 (expect rules same as X0, x1's exe at
# 161880b, whose crates equal f126bf5's; cached arms), S70, S50. w1's env (LT_ON_TOP=1 LT_EXTRAS_N=728, where scoring is
# most of the mine): W70, W50 against WC (X0's exe under that env, cached by ovgate.sh). JOBS=2. Usage: from the scorecap
# worktree under run.ps1: [ARMS="S50 W50"] scgate.sh <salts...> (default all five arms)
set -o pipefail
X="$LOCALAPPDATA/claude-runs/tatic/ltm-exes"; J="$LOCALAPPDATA/claude-runs/tatic/2026-11-27-j1-ltontop"; T="$LOCALAPPDATA/cargo-targets/tatic-scorecap"
(git rev-parse HEAD && git diff --stat) > "$RUN_DIR/main.txt"
cargo build --release -p church-bv -j 8 --target-dir "$T" > "$RUN_DIR/build.log" 2>&1 || exit 1
w='LT_ON_TOP=1\nLT_EXTRAS_N=728\n'
for a in S100:100: S70:70: S50:50: W70:70:w W50:50:w; do
  n=${a%%:*}; r=${a#*:}; v=${r%%:*}; e=${r#*:}
  cp -f "$T/release/church-bv.exe" "$X/$n.exe" || exit 1
  { [ -n "$e" ] && printf "$w"; echo "RULEMINER_SCORE_VISIT=$v"; } > "$X/$n.exe.env"
done
base="$RUN_DIR"; rc=0; cache="$(cygpath -w "$J/cache")"
gate() { mkdir -p "$base/$2"; RUN_DIR="$base/$2" JOBS=2 ARM_MB=20480 ARM_CACHE="$cache" bash scripts/gate/streams_ab.sh "$(cygpath -d "$X/$1.exe")" "$(cygpath -d "$X/$2.exe")" "${@:3}" > "$base/$2.log" 2>&1 || rc=1; }
arms=${ARMS:-S100 S70 S50 W70 W50}
for c in $arms; do case $c in W*) gate WC $c "$@";; *) gate X0 $c "$@";; esac; done
for c in $arms; do echo "$c:"; grep -h '^salt .*: M\|^total\|^streams_ab' "$base/$c.log"; done > "$base/summary.txt"
# per arm: M, held-out M and job CPU, control/arm
echo "$(for c in $arms; do grep -h '^total [AB]:' "$base/$c.log" | awk -v c=$c -F'[;:,] *' '{for(i=1;i<=NF;i++){if($i~/^M /)m[NR]=substr($i,3); if($i~/^held /)h[NR]=substr($i,6); if($i~/^job cpu /)u[NR]=substr($i,9)}} END{printf "%s M %s/%s held %s/%s cpu %s/%s; ", c, m[1], m[2], h[1], h[2], u[1], u[2]}'; done)" > "$base/headline.txt"
exit $rc
