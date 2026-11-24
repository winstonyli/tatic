#!/bin/bash
# g2: callgrind instruction counts of the tax build (.worktrees/ctax, TAXMODE 0) on m2 / held13 in WSL Ubuntu: the Ir of the outermost inst_rec calls and their memo inserts, against the whole process, for instructions per instantiation tick. Usage (from git-bash): MSYS_NO_PATHCONV=1 wsl bash <this> [m2|held13 ...] [-- modes]; output $OUT/<w>-<mode>.cg (default $HOME/ctax-cg); modes 1-3 give the tax per site on the same build.
set -e
repo="/mnt/c/Users/Winston Li/Documents/GitHub/tatic/.worktrees/ctax"
main="/mnt/c/Users/Winston Li/Documents/GitHub/tatic"
export CARGO_TARGET_DIR=$HOME/tatic-ctax-cg-target CARGO_PROFILE_RELEASE_DEBUG=true
(cd "$repo" && cargo build --release -p church-bv --bin church-bv -j ${JOBS:-10} 2>&1 | grep -E "^(error|warning: unused)|Finished" | head)
exe=$CARGO_TARGET_DIR/release/church-bv
out=${OUT:-$HOME/ctax-cg}; mkdir -p "$out"
ws=(); while [ $# -gt 0 ] && [ "$1" != -- ]; do ws+=("$1"); shift; done; [ "${1:-}" = -- ] && shift; modes=("${@:-0}")
for w in "${ws[@]:-m2}"; do for m in "${modes[@]}"; do
  if [ "$w" = m2 ]; then e=(CHECK_FAMILY=cmp3d "CHECK_RULES=$main/docs/runs/2026-11-07/m2-inputs/rules.txt" "CHECK_LAWFILE=$main/docs/runs/2026-11-07/m2-inputs/laws_serve_100.txt")
  else e=("CHECK_RULES=/mnt/c/Users/Winston Li/AppData/Local/claude-runs/tatic/2026-11-22-ltf-gate/s1_A/cold_streams_streams_3_none/rules.txt" "CHECK_LAWFILE=$main/crates/church-bv/data/held_13.txt"); fi
  ( cd /tmp && env TAXMODE=$m "${e[@]}" valgrind --tool=callgrind --callgrind-out-file="$out/$w-$m.cg" --dump-instr=no --compress-strings=no "$exe" proof-cost-split < /dev/null > "$out/$w-$m.out" 2> "$out/$w-$m.err" )
  grep -E "tax:|not-proved" "$out/$w-$m.out"; grep -E "Collected" "$out/$w-$m.err"
done; done
