#!/bin/bash
# ensure_check.sh [root]: a decline at a condition is spelled `ensure(ok, why)` (crates/tatic/src/jit/shape.rs), the one
# home. `.then_some(()).ok_or(Why::` (or `.ok_or(if `) in any other tracked .rs file under crates/ (test files included) fails. No
# allowlist. It matches that one spelling on one line: a cause bound to a name first, or `ok_or_else`, is not seen.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git ls-files 'crates/*.rs' | grep -vx 'crates/tatic/src/jit/shape.rs' | while read -r f; do
  awk -v f="$f" '/\.then_some\(\(\)\)\.ok_or\((if |Why::)/ { print f ":" NR }' "$f"; done)
[ -z "$bad" ] || { echo "ensure_check: then_some(()).ok_or(Why::..) outside crates/tatic/src/jit/shape.rs (call ensure):"; echo "$bad"; exit 1; }
echo "ensure_check: ok"
