#!/bin/bash
# ensure_check.sh [root]: a decline at a condition is spelled `ensure(ok, why)` (crates/tatic/src/jit/shape.rs), the one
# home. `.then_some(()).ok_or(Why::` (or `.ok_or(if `) in any other tracked .rs file under crates/ (test files included) fails. No
# allowlist. It matches that one spelling on one line: a cause bound to a name first, or `ok_or_else`, is not seen.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git grep -nE '\.then_some\(\(\)\)\.ok_or\((if |Why::)' -- 'crates/*.rs' ':!crates/tatic/src/jit/shape.rs' | cut -d: -f1,2)
[ -z "$bad" ] || { echo "ensure_check: then_some(()).ok_or(Why::..) outside crates/tatic/src/jit/shape.rs (call ensure):"; echo "$bad"; exit 1; }
echo "ensure_check: ok"
