#!/bin/bash
# row_value_check.sh [root]: an operator's value is `PrimOp::value` (crates/tatic/src/lang/term.rs), the one function
# eval, the fold step's checker and the specialiser call, so a fold agrees with eval by construction. `row().value` in
# any other tracked .rs file under crates/ (test files included) fails. No allowlist.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git ls-files 'crates/*.rs' | grep -vx 'crates/tatic/src/lang/term.rs' | while read -r f; do
  awk -v f="$f" '/row\(\)\.value/ { print f ":" NR }' "$f"; done)
[ -z "$bad" ] || { echo "row_value_check: row().value outside crates/tatic/src/lang/term.rs (call PrimOp::value):"; echo "$bad"; exit 1; }
echo "row_value_check: ok"
