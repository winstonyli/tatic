#!/bin/bash
# f1 tax build: church-bv release with the suspension-cost tax patch (docs/runs/2026-11-23/patches/ctax.patch) in .worktrees/ctax, own target dir, large OS pages compiled off so counts don't wander (ICOUNT.md)
cd "/c/Users/Winston Li/Documents/GitHub/tatic/.worktrees/ctax" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-ctax"
export CXXFLAGS_x86_64_pc_windows_msvc="-DMI_DEFAULT_ALLOW_LARGE_OS_PAGES=0 -DMI_DEFAULT_ARENA_RESERVE=65536"
cargo build --release -p church-bv --bin church-bv -j 10 2>&1 | grep -E "^(error|warning)|Finished|-->" | head -30
test -f "$CARGO_TARGET_DIR/release/church-bv.exe"
