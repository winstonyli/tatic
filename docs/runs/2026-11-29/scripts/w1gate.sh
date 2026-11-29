#!/bin/bash
# w1 (2026-11-29): gate for scoring tables built as the round's table plus one rule (RuleTable::plus). Arms: B = HEAD, W = HEAD
# plus the main tree's uncommitted crates/ diff (saved as w1.patch here); both with docs/runs/2026-11-28/patches/icmine.patch and
# large pages off. Each runs w1's mine 0 (icmine.sh's inputs) at scoring cap 50 and 100: chosen rules against m3's cap-50 mine
# and j1's saved cap-100 rules, then icount B W W B at cap 50 on CPUs 0-5, one run each. Usage under run.ps1: w1gate.sh
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; G="$root/.claude/worktrees"; T="$LOCALAPPDATA/cargo-targets"; R="$LOCALAPPDATA/claude-runs/tatic"
I="$R/j1-icmine"; ref50="$R/2026-11-28-m3-icmine/mine_N.log"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
git -C "$root" diff -- crates/ > "$RUN_DIR/w1.patch" || exit 1
for n in B W; do
  wt="$G/w1$n"; [ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" HEAD > "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  (cd "$wt" && { git diff --quiet || git checkout -- .; } && git apply "$root/docs/runs/2026-11-28/patches/icmine.patch" \
    && { [ $n = B ] || git apply "$RUN_DIR/w1.patch"; } && git rev-parse HEAD && git diff --stat \
    && cargo build --release -p church-bv -j 8 --target-dir "$T/tatic-w1$n") >> "$RUN_DIR/build_$n.log" 2>&1 || exit 1
  cp -f "$T/tatic-w1$n/release/church-bv.exe" "$RUN_DIR/$n.exe" || exit 1
done
cp -f "$I/env.txt" "$RUN_DIR/env50.txt"; { cat "$I/env.txt"; echo RULEMINER_SCORE_VISIT=100; } > "$RUN_DIR/env100.txt"
grep '^RULEMINER chosen' "$ref50" > "$RUN_DIR/ref50.txt"; cp -f "$I/chosen_saved.txt" "$RUN_DIR/ref100.txt"
for cap in 50 100; do for n in B W; do
  s=$(date +%s.%N); "$RUN_DIR/$n.exe" mine "$(cygpath -w "$RUN_DIR/env$cap.txt")" > "$RUN_DIR/mine_${n}$cap.log" 2>&1 || exit 1; e=$(date +%s.%N)
  grep '^RULEMINER chosen' "$RUN_DIR/mine_${n}$cap.log" | cmp -s - "$RUN_DIR/ref$cap.txt" && r="rules same" || r="rules DIFFER"
  echo "$n cap $cap: $r ($(grep -c '^RULEMINER chosen' "$RUN_DIR/mine_${n}$cap.log") rules); wall $(awk "BEGIN{print $e - $s}") s" | tee -a "$RUN_DIR/summary.txt"
done; done
for n in B W W B; do
  o="$RUN_DIR/ic_$n.$(date +%H%M%S).txt"
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -w "$RUN_DIR/$n.exe")" -Runs 1 -Cpu 0,1,2,3,4,5 \
    -ExeArgs "mine,$(cygpath -d "$RUN_DIR/env50.txt")" -TimeoutSec 3600 > "$o" 2>&1 || exit 1
  echo "$n $(awk -F'\t' '$1 ~ /^[0-9]+$/ {print $3}' "$o")" | tee -a "$RUN_DIR/summary.txt"
done
for n in B W; do git -C "$root" worktree remove --force "$G/w1$n" && rm -rf "$T/tatic-w1$n"; done
tr '\n' ' ' < "$RUN_DIR/summary.txt" > "$RUN_DIR/headline.txt"
