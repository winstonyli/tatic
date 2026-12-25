#!/bin/bash
# The kernel's tests under WSL2, eight times over, for the stack test that failed when glibc reused a larger stack; target dir under $HOME.
export CARGO_TARGET_DIR="$HOME/tatic-z1-target"
cargo test -j 6 -p tatic-kernel --no-run 2>&1 | tail -2
ok=0; for i in 1 2 3 4 5 6 7 8; do cargo test -j 6 -p tatic-kernel 2>&1 | grep -E "^test result: (ok|FAILED)\. 9|FAILED|bytes left" ; [ ${PIPESTATUS[0]} = 0 ] && ok=$((ok+1)); done
echo "kernel tests under WSL2: $ok of 8 runs pass" | tee "$RUN_DIR/headline.txt"; [ $ok = 8 ]
