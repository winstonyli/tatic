#!/bin/bash
# b4 build: build example b4_alloc (release) in tree $1 with target dir tatic-b4-$2, copy exe to scratch as b4_$2.exe. Args: <tree path> <old|new>
B="C:/Users/Winston Li/AppData/Local/Temp/claude/s/313291975619/scratchpad/b4"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-b4-$2"
cd "$1" || exit 2
mkdir -p crates/tatic/examples && cp "$B/b4_alloc.rs" crates/tatic/examples/b4_alloc.rs
cargo build --release -j 6 -p tatic --example b4_alloc > "$B/build_$2.log" 2>&1 || { tail -30 "$B/build_$2.log"; exit 1; }
grep -aq "Compiling tatic " "$B/build_$2.log" || { echo "no Compiling tatic"; exit 1; }
cp "$CARGO_TARGET_DIR/release/examples/b4_alloc.exe" "$B/b4_$2.exe" || exit 1
echo "b4 built $2" > "${RUN_DIR:?}/headline.txt"
