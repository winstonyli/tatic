#!/usr/bin/env bash
# v0.12 closure-loop count probe. `loop-icount.sh <arm>` applies patches/v012-loop-icount.patch (ignored tests
# `jit::tests::closure_loop_direct_icount_20k` and `_200k`: the `Direct` loop of
# `lower_wat.rs#env_word_loops_run_and_match_eval` through `JitEngine::apply` once, applied to [7, N], so the count is
# the one the gate sees), builds the lib test exe (`cargo test --no-run --message-format=json`; the `executable` of the
# `tatic` lib test's compiler-artifact line), copies it to $RUN_DIR, runs it once directly (icount.ps1 drops its
# output) to read the printed `install:` line, then `icount.ps1 -Runs 5 -Cpu 4` on both tests and prints
# (median 200k - median 20k) / 180000 instructions per iteration, or `interpreted` when the term was not installed.
# The patch is reverted in a trap (`git apply`/`git apply -R`: works on a dirty tree). Exit 2 without RUN_DIR; launch as
# `run.ps1 -Kind probe -Name v012-loop-icount-<arm> -Affinity CFF -Command "bash <this> <arm>"`.
set -u
here=$(cd "$(dirname "$0")" && pwd)
patch="$here/../patches/v012-loop-icount.patch"
arm=${1:?arm}
[ -n "${RUN_DIR:-}" ] || { echo "loop-icount.sh: RUN_DIR not set (launch through run.ps1)" >&2; exit 2; }
run_dir=$(cygpath -u "$RUN_DIR")
cd "$here/../../../.." || exit 2
git apply "$patch" || { echo "loop-icount.sh: patch does not apply" >&2; exit 2; }
trap 'git apply -R "$patch"' EXIT
cargo test -j 10 -p tatic --lib --no-run --message-format=json > "$run_dir/build-$arm.json" 2> "$run_dir/build-$arm.err" \
  || { echo "loop-icount.sh: build failed (see $run_dir/build-$arm.err)" >&2; exit 2; }
exe=$(grep -a '"reason":"compiler-artifact"' "$run_dir/build-$arm.json" | grep -a '"kind":\["lib"\]' | grep -a '"name":"tatic"' \
  | grep -a '"test":true' | grep -a '"executable":"' | sed -E 's/.*"executable":"([^"]*)".*/\1/; s/\\/\//g' | tail -1)
[ -f "$exe" ] || { echo "loop-icount.sh: no lib test executable ($exe)" >&2; exit 2; }
cp "$exe" "$run_dir/tatic-lib-$arm.exe"
copy="$run_dir/tatic-lib-$arm.exe"
t=jit::tests::closure_loop_direct_icount
"$copy" "${t}_200k" --exact --ignored --nocapture > "$run_dir/direct-$arm.log" 2>&1
install=$(tr -d '\r' < "$run_dir/direct-$arm.log" | grep -a '^install:')
echo "$install"
case "$install" in
  *"compiled=1 interpreted=0"*) ;;
  *) echo interpreted | tee "$run_dir/headline.txt"; exit 0 ;;
esac
med() {
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -w "$copy")" -Runs 5 -Cpu 4 \
    -ExeArgs "$1,--exact,--ignored" | tee "$run_dir/icount-$arm-$2.tsv" >&2
  tr -d '\r' < "$run_dir/icount-$arm-$2.tsv" | grep -aE '^[0-9]+	[0-9]+	[0-9]+$' | cut -f3 | sort -n | sed -n 3p
}
m20=$(med "${t}_20k" 20k); m200=$(med "${t}_200k" 200k)
[ -n "$m20" ] && [ -n "$m200" ] || { echo "loop-icount.sh: no counts" >&2; exit 2; }
r=$(awk -v a="$m20" -v b="$m200" 'BEGIN { printf "%.2f", (b - a) / 180000 }')
echo "median 20k=$m20 200k=$m200 per-iteration=$r"
echo "$r instructions per iteration (arm $arm)" > "$run_dir/headline.txt"
echo "$r"
