#!/bin/bash
# y2 probe build: church-bv release with the inst-probe patch, own target dir
cd "/c/Users/Winston Li/Documents/GitHub/tatic/.worktrees/inst-probe" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-instprobe"
cargo build --release -p church-bv --bin church-bv -j 10 2>&1 | grep -E "^(error|warning: unused)|Finished|-->" | head -20
test -f "$CARGO_TARGET_DIR/release/church-bv.exe"
