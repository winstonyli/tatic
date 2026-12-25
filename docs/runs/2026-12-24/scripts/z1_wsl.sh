#!/bin/bash
# The JIT's tests under WSL2 for the built short-thread path (tatic lib, filter jit::), in a target dir under $HOME.
export CARGO_TARGET_DIR="$HOME/tatic-z1-target"
cargo test -j 6 -p tatic --lib jit::
