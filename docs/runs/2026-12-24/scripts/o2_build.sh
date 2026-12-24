#!/bin/bash
# e4 build: release example c3_alloc in tree e4/$1 with target dir tatic-e4-$1, copy exe to scratch e4/c3_$1.exe. Args: <old|new>
B="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/e4"
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-e4-$1"
cd "$B/$1" || exit 2
mkdir -p crates/tatic/examples && cp "$B/c3_alloc.rs" crates/tatic/examples/c3_alloc.rs
cargo build --release -j 6 -p tatic --example c3_alloc > "$B/build_$1.log" 2>&1 || { tail -n 30 "$B/build_$1.log"; exit 1; }
grep -aq "Compiling tatic " "$B/build_$1.log" || { echo "no Compiling tatic"; exit 1; }
cp "$CARGO_TARGET_DIR/release/examples/c3_alloc.exe" "$B/c3_$1.exe" || exit 1
echo "e4 built $1" > "${RUN_DIR:?}/headline.txt"
