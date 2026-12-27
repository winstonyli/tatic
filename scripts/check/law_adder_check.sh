#!/bin/bash
# law_adder_check.sh [root]: a `Laws` is filled by the gate only. No tracked .rs file under crates/ names
# `add_checked_law` (as a whole word, comments included) outside crates/tatic/src/verify/spec_check.rs, which defines
# it, crates/tatic/src/gate/, whose law.rs is its one caller, and test code (tests/, tests.rs, *_tests.rs, testing/),
# so no path adds a law the kernel did not check (CLAUDE.md). The test-code carve-out is by file name only.
# Path carve-outs only; no allowlist.
. "$(dirname "$0")/lib.sh"
cd "${1:-$here/../..}" || exit 2
bad=$(git ls-files 'crates/*.rs' | grep -vE '^crates/tatic/src/(verify/spec_check\.rs$|gate/)' | not_test_code |
  xargs -r grep -nw add_checked_law /dev/null)
[ -z "$bad" ] || { echo "law_adder_check: only spec_check.rs, gate/ and test code name add_checked_law"; echo "$bad"; exit 1; }
echo "law_adder_check: ok"
