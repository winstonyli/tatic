#!/bin/bash
# frame_slot_check.sh [root]: a row whose operand is a frame slot says so in `Row::frame_slot`
# (crates/tatic-wasm/src/machine.rs), which the shape check and `Entry::locals` read. A pattern naming both rows
# (`"local.get" | "local.set"`, either order, on one line) in a tracked crates/ .rs file fails. No allowlist.
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git ls-files 'crates/*.rs' | while read -r f; do
  awk -v f="$f" '/"local\.[gs]et"[ \t]*\|[ \t]*"local\.[gs]et"/ { print f ":" NR }' "$f"; done)
[ -z "$bad" ] || { echo "frame_slot_check: a pattern names local.get | local.set (read Row::frame_slot):"; echo "$bad"; exit 1; }
echo "frame_slot_check: ok"
