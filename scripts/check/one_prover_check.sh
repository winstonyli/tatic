#!/bin/bash
# one_prover_check.sh [root]: the gate is the one prover. No tracked .rs file under crates/tatic/src/ names `tatic_kernel`
# except through `tatic_kernel::CHECK_STACK`, outside gate.rs, gate/ and test code (tests/, tests.rs, *_tests.rs,
# testing/), so no second prover can come back (CLAUDE.md). A `use tatic_kernel::{..}` is flagged on its own line. The
# kernel is also reachable through `tatic_wasm::encoding` (its `holds` is a public check), so a line naming both, or a
# `use tatic_wasm::{` group left open across lines, is flagged too. The test-code carve-out is by file name only (a
# production file named `*_tests.rs` or under `testing/` would be skipped).
# Path carve-outs only; no allowlist.
. "$(dirname "$0")/lib.sh"
cd "${1:-$here/../..}" || exit 2
bad=$(git ls-files 'crates/tatic/src/*.rs' | grep -vE '^crates/tatic/src/gate(\.rs$|/)' | not_test_code |
  xargs -r grep -nE 'tatic_kernel|tatic_wasm.*encoding|tatic_wasm::\{[^}]*$' /dev/null |
  sed -E 's/tatic_kernel::CHECK_STACK([^A-Za-z0-9_]|$)/\1/g' | grep -E 'tatic_kernel|tatic_wasm')
[ -z "$bad" ] || { echo "one_prover_check: only gate.rs and gate/ use the kernel or tatic_wasm::encoding (tatic_kernel::CHECK_STACK is the one exception)"; echo "$bad"; exit 1; }
echo "one_prover_check: ok"
