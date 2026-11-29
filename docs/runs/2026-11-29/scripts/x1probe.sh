#!/bin/bash
# x1 (2026-11-29): instructions in one scoring rule table build (Rules::with_mined), from tableprobe.patch's ignored test
# on main: builds over the first k of j1's 243 chosen rules, at k 0, 133 (a scoring's mean) and 243 with 1000 builds,
# and at k 133 with none; icount, 3 runs each on CPU 4, large pages off. One build = (count - count at none) / 1000.
# Usage under run.ps1: x1probe.sh
set -o pipefail
root="$HOME/Documents/GitHub/tatic"; wt="$root/.claude/worktrees/x1"; T="$LOCALAPPDATA/cargo-targets/tatic-x1"
I="$LOCALAPPDATA/claude-runs/tatic/j1-icmine/chosen_saved.txt"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
[ -d "$wt" ] || git -C "$root" worktree add --detach "$wt" HEAD > "$RUN_DIR/build.log" 2>&1 || exit 1
(cd "$wt" && { git diff --quiet || git checkout -- .; } && git apply "$root/docs/runs/2026-11-29/patches/tableprobe.patch" && git rev-parse HEAD \
  && cargo test --release -p church-bv --lib --no-run -j 8 --target-dir "$T") >> "$RUN_DIR/build.log" 2>&1 || exit 1
exe=$(sed -n 's/.*Executable unittests src.lib.rs (\(.*church_bv-[0-9a-f]*\.exe\))$/\1/p' "$RUN_DIR/build.log" | tail -1); exe=$(cygpath -u "$exe"); [ -f "$exe" ] || exit 1
name=rewrite::rules::probe_tests::table_build_probe
for arm in "133 0" "0 1000" "133 1000" "243 1000"; do d="$RUN_DIR/k${arm% *}_r${arm#* }"; mkdir -p "$d"
  cp -f "$exe" "$d/"; cp -f "$I" "$d/rules.txt"; echo "$arm" > "$d/probe.txt"; e="$d/$(basename "$exe")"
  "$e" --ignored --exact "$name" --nocapture --test-threads 1 2>&1 | grep -E '^k |test result' | tee -a "$RUN_DIR/direct.txt" || exit 1
  powershell -NoProfile -File "$(cygpath -w "$HOME/.claude/samply/icount.ps1")" -Exe "$(cygpath -w "$e")" -Runs 3 -Cpu 4 \
    -ExeArgs "--ignored,--exact,$name,--test-threads,1" -Out "$(cygpath -w "$d/ic")" > "$d/icount.txt" 2>&1 || exit 1
  echo "k ${arm% *} reps ${arm#* }: $(tail -1 "$d/icount.txt")" | tee -a "$RUN_DIR/summary.txt"
done
(cd "$root" && git worktree remove --force "$wt") && rm -rf "$T"
tail -4 "$RUN_DIR/summary.txt" | tr '\n' ' ' > "$RUN_DIR/headline.txt"
