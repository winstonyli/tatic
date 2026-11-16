#!/bin/bash
# raw_check.sh [file]: the lowering emits `Ins::Raw` lines through `raw(` only inside `emit_wrapping_div` (whose
# `i64.div_s` and `i32.and` have no table row); every other instruction is a row (CLAUDE.md). A violation is a
# non-comment line with `raw(` (not the `fn raw(` definition) or `Ins::Raw(` (allowed also inside `raw` itself, the one
# place that builds it) outside `emit_wrapping_div`. A `mod` line resets the current function, so a line in a module is
# not attributed to the function before it. Default file: crates/tatic/src/jit/lower_wat.rs. No allowlist.
cd "$(dirname "$0")/../.." || exit 2
f="${1:-crates/tatic/src/jit/lower_wat.rs}"
bad=$(awk '
  /^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?mod[[:space:]]/ { cur = "" }
  /^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?fn[[:space:]]/ { s = $0; sub(/^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?fn[[:space:]]+/, "", s); sub(/[^A-Za-z0-9_].*/, "", s); cur = s }
  /^[[:space:]]*\/\// { next }
  cur == "emit_wrapping_div" { next }
  /(^|[^A-Za-z0-9_])raw\(/ && !/fn[[:space:]]+raw\(/ { print FILENAME ":" NR ": in " (cur == "" ? "(top level)" : cur) ": " $0; next }
  /Ins::Raw\(/ && cur != "raw" { print FILENAME ":" NR ": in " (cur == "" ? "(top level)" : cur) ": " $0 }
' "$f")
[ -z "$bad" ] || { echo "raw_check: a raw( call or Ins::Raw( outside emit_wrapping_div; emit a table row instead"; echo "$bad"; exit 1; }
echo "raw_check: ok"
