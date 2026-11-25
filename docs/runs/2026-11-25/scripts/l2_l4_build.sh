#!/bin/bash
# l2 and l4 (2026-11-25): builds church-bv at the sweep profile into $RUN_DIR/exe_<name>: l2a (lag at 5620db7, before l2),
# l2b (lag at b1ed76b, l2: lemma proofs kept only in tests), and l4main / l4lag (a03b66a and f228f5f with
# docs/runs/2026-11-25/patches/l4-worker-pid.patch, which writes each task's worker pid beside its log; throwaway worktrees
# .claude/worktrees/l4-main and l4-lag). Usage: l2_l4_build.sh <lag worktree>
lag="$1"; wt="$lag/.."
build() { # <tree> <target dir> <name>
  (cd "$1" && CARGO_TARGET_DIR="$2" cargo build --profile sweep -j 8 -p church-bv && mkdir -p "$RUN_DIR/exe_$3" &&
    cp "$2/sweep/church-bv.exe" "$RUN_DIR/exe_$3/" && echo "built $3 at $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo -dirty)" | tee -a "$RUN_DIR/built.txt")
}
T="$LOCALAPPDATA/cargo-targets"
build "$lag" "$T/tatic-lag" l2b || exit 1
# l2a: the two files l2 changed, back at 5620db7, then restored
(cd "$lag" && git checkout 5620db7 -- crates/church-bv/src/rewrite/plan.rs crates/church-bv/src/job.rs) || exit 1
build "$lag" "$T/tatic-lag" l2a; rc=$?
(cd "$lag" && git checkout HEAD -- crates/church-bv/src/rewrite/plan.rs crates/church-bv/src/job.rs) || exit 1
[ $rc = 0 ] || exit 1
build "$wt/l4-main" "$T/tatic-lag-main" l4main || exit 1
build "$wt/l4-lag" "$T/tatic-lag" l4lag || exit 1
echo "built l2a l2b l4main l4lag" > "$RUN_DIR/headline.txt"
