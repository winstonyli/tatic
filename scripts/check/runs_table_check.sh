#!/bin/bash
# runs_table_check.sh [root]: every non-blank line of docs/runs.md is one table row, starting and ending with `|`, so a
# row split by a stray CR or newline in a cell (d1 and y3, 2026-11-29/30) or pasted with a diff's `+` fails; and every
# row has the header's cell count, so a `|` left unescaped in a cell (run.ps1 writes `\|`) fails. No allowlist.
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(tr -d '\r' < docs/runs.md | awk '
  function cells(s) { gsub(/\\\|/, "", s); return gsub(/\|/, "", s) - 1 }
  !NF { next }
  !(/^\|/ && /\| *$/) { print NR ": " substr($0, 1, 80); next }
  !n { n = cells($0) }
  cells($0) != n { print NR ": " cells($0) " cells, header " n ": " substr($0, 1, 80) }')
[ -z "$bad" ] || { echo "runs_table_check: not one table row per line in docs/runs.md:"; echo "$bad"; exit 1; }
echo "runs_table_check: ok"
