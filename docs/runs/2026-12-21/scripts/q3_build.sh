#!/bin/bash
# usage: build.sh <arm>  (cwd = worktree) builds q3_time release into tatic-q3 and copies exe out
set -e
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/q3/os"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-q3"
cargo build --release -j 6 -p tatic --example q3_time 2>&1 | tee "$S/build_$1.log"
cp "$CARGO_TARGET_DIR/release/examples/q3_time.exe" "$S/q3_$1.exe"
ls -l "$S/q3_$1.exe"
echo "headline: built $1" > "$RUN_DIR/headline.txt"
