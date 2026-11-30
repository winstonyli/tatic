#!/bin/bash
# runs_table_check.sh [root]: every non-blank line of docs/runs.md is one table row, starting and ending with `|`, so a
# row split by a stray CR or newline in a cell (d1 and y3, 2026-11-29/30) or pasted with a diff's `+` fails. No allowlist.
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(tr -d '\r' < docs/runs.md | awk 'NF && !(/^\|/ && /\| *$/) { print NR ": " substr($0, 1, 80) }')
[ -z "$bad" ] || { echo "runs_table_check: not one table row per line in docs/runs.md:"; echo "$bad"; exit 1; }
echo "runs_table_check: ok"
