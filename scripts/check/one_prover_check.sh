#!/bin/bash
# one_prover_check.sh [root]: the gate is the one prover. No tracked .rs file under crates/tatic/src/ names `tatic_kernel`
# except through `tatic_kernel::CHECK_STACK`, outside gate.rs, gate/ and test code (tests/, tests.rs, *_tests.rs,
# testing/), so no second prover can come back (CLAUDE.md). A `use tatic_kernel::{..}` is flagged on its own line.
# Path carve-outs only; no allowlist.
. "$(dirname "$0")/lib.sh"
cd "${1:-$here/../..}" || exit 2
bad=$(git ls-files 'crates/tatic/src/*.rs' | grep -vE '^crates/tatic/src/gate(\.rs$|/)' | not_test_code |
  xargs -r grep -nE 'tatic_kernel' /dev/null | sed -E 's/tatic_kernel::CHECK_STACK([^A-Za-z0-9_]|$)/\1/g' | grep 'tatic_kernel')
[ -z "$bad" ] || { echo "one_prover_check: only gate.rs and gate/ use the kernel (tatic_kernel::CHECK_STACK is the one exception)"; echo "$bad"; exit 1; }
echo "one_prover_check: ok"
