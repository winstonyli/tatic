#!/bin/bash
# The JIT's tests (tatic lib, filter jit::) and the kernel's under WSL2, for the built short-thread path and the install's stack room, in a target dir under $HOME.
export CARGO_TARGET_DIR="$HOME/tatic-z1-target"
cargo test -j 6 -p tatic --lib jit:: && cargo test -j 6 -p tatic-kernel
