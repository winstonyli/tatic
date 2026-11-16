#!/bin/bash
# raw_check.sh [file]: the lowering emits `Ins::Raw` lines through `raw(` only inside `emit_wrapping_div` (whose
# `i64.div_s` and `i32.and` have no table row); every other instruction is a row (CLAUDE.md). A call is a non-comment
# line with `raw(` that is not the `fn raw(` definition. Default file: crates/tatic/src/jit/lower_wat.rs. No allowlist.
cd "$(dirname "$0")/../.." || exit 2
f="${1:-crates/tatic/src/jit/lower_wat.rs}"
bad=$(awk '
  /^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?fn[[:space:]]/ { s = $0; sub(/^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?fn[[:space:]]+/, "", s); sub(/[^A-Za-z0-9_].*/, "", s); cur = s }
  /^[[:space:]]*\/\// { next }
  /(^|[^A-Za-z0-9_])raw\(/ && !/fn[[:space:]]+raw\(/ && cur != "emit_wrapping_div" { print FILENAME ":" NR ": in " (cur == "" ? "(top level)" : cur) ": " $0 }
' "$f")
[ -z "$bad" ] || { echo "raw_check: a raw( call outside emit_wrapping_div; emit a table row instead"; echo "$bad"; exit 1; }
echo "raw_check: ok"
