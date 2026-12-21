#!/bin/bash
# a2, a3: build three test exes into one target dir, in turn: the tree before x1 (382112ef), x1 (03e8a6c6), and the t4
# spike patch on x1 (worktree spike-x1). Copies them to <scratch>/z1/{base,x1,spike}.exe. Ran as <scratch>/z1/build.sh (through run.ps1);
# the worktree replay-ab was made at 382112ef beforehand.
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/z1"
W="C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-a23"
one() { # dir name
  cd "$1" || exit 2
  cargo test -p tatic -j 6 --lib --no-run > "$S/build_$2.txt" 2>&1 || { grep -a -A14 '^error' "$S/build_$2.txt" | head -120 > "$S/builderr_$2.txt"; echo "build $2 failed, see builderr_$2.txt" > "${RUN_DIR:?}/headline.txt"; exit 1; }
  exe=$(grep -a "Executable unittests" "$S/build_$2.txt" | sed -n 's/.*(\(.*\))$/\1/p' | tail -1)
  cp "$exe" "$S/$2.exe" || exit 1
}
one "$W/replay-ab" base
git -C "$W/replay-ab" checkout -q --detach 03e8a6c6 || exit 2
one "$W/replay-ab" x1
one "$W/spike-x1" spike
echo "built base, x1, spike" > "${RUN_DIR:?}/headline.txt"
