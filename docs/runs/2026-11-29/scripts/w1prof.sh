#!/bin/bash
# y2 (2026-11-29): samply profile of w1's mine 0 at scoring cap 50 after w1's scoring table insert (3446fd0 with
# icmine.patch, large pages off, debug info), beside m3's profile of the same mine before it (named_N.log in
# 2026-11-28-m3-icmine): what leads once the per-scoring rebuild is gone, and what the round table's copy costs. The mine runs
# once directly first (rules against m3's). Usage under run.ps1: w1prof.sh [frames <run dir>] (frames: rebuild the same exe
# into <run dir>/R, check its self table is the profile's, and print exact inclusive shares of the table copy and insert)
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; wt="$root/.claude/worktrees/y2"; T="$LOCALAPPDATA/cargo-targets/tatic-y2"
I="$LOCALAPPDATA/claude-runs/tatic/j1-icmine"; M3="$LOCALAPPDATA/claude-runs/tatic/2026-11-28-m3-icmine"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536" CARGO_PROFILE_RELEASE_DEBUG=true
[ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" 3446fd0 > "$RUN_DIR/build.log" 2>&1 || exit 1
(cd "$wt" && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" && git rev-parse HEAD && git diff --stat \
  && cargo build --release -p church-bv -j 8 --target-dir "$T") >> "$RUN_DIR/build.log" 2>&1 || exit 1
if [ "$1" = frames ]; then R="$2/R"; mkdir -p "$R"
  cp -f "$T/release/church-bv.exe" "$T/release/church_bv.pdb" "$2/W/pcs.json.gz" "$2/W/pcs.json.syms.json" "$R/" || exit 1
  F=church_bv::rewrite::rules::Rules::plus,church_bv::rewrite::rules::RuleTable::plus,church_bv::miner::rounds::Scorer::round_rules,church_bv::miner::rounds::impl$1::round_rules,church_bv::rewrite::rules::Rules::with_mined
  PROF_FRAMES=$F PROF_PARENTS=church_bv::rewrite::rules::RuleTable::plus python -P "$root/docs/runs/2026-10-18/scripts/prof_named.py" "$R" "$R/church-bv.exe" < /dev/null > "$RUN_DIR/named_R.log" 2>&1 || exit 1
  cmp -s <(sed -n '/== self/,/== inclusive/p' "$R/named.txt") <(sed -n '/== self/,/== inclusive/p' "$2/W/named.txt") && r="self table same" || r="self table DIFFERS"
  rm -f "$R/church-bv.exe"; (cd "$root" && git worktree remove --force "$wt") && rm -rf "$T"
  { echo "$r"; grep -A6 -E "^== (inclusive [a-z]|inside)" "$R/named.txt"; } | tee "$RUN_DIR/summary.txt" | tr '\n' ' ' > "$RUN_DIR/headline.txt"; exit 0
fi
mkdir -p "$RUN_DIR/W"; cp -f "$T/release/church-bv.exe" "$T/release/church_bv.pdb" "$RUN_DIR/W/" || exit 1
cp -f "$I/env.txt" "$RUN_DIR/env.txt"
"$RUN_DIR/W/church-bv.exe" mine "$(cygpath -w "$RUN_DIR/env.txt")" > "$RUN_DIR/mine_W.log" 2>&1 || exit 1
cmp -s <(grep '^RULEMINER chosen' "$RUN_DIR/mine_W.log") <(grep '^RULEMINER chosen' "$M3/mine_N.log") && r="rules same" || r="rules DIFFER"
powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/profile.ps1")" -Exe "$(cygpath -d "$RUN_DIR/W/church-bv.exe")" \
  -Out "$(cygpath -w "$RUN_DIR/W/pcs.json.gz")" -ExeArgs "mine,$(cygpath -d "$RUN_DIR/env.txt")" -TimeoutSec 3600 > "$RUN_DIR/prof_W.log" 2>&1 || exit 1
python -P "$root/docs/runs/2026-10-18/scripts/prof_named.py" "$RUN_DIR/W" "$RUN_DIR/W/church-bv.exe" < /dev/null > "$RUN_DIR/named_W.log" 2>&1 || exit 1
rm -f "$RUN_DIR/W/church-bv.exe"
(cd "$root" && git worktree remove --force "$wt") && rm -rf "$T"
echo "W: $r; profiled" | tee "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
