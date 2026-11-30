#!/usr/bin/env bash
# runs_table_check_check.sh: runs_table_check.sh passes whole rows (CRLF too) and fails on a split row, a `+|` row and a row
# whose cell count is not the header's.
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir -p "$t/scripts/check" "$t/docs" && cp "$here/runs_table_check.sh" "$t/scripts/check/"
cd "$t" || exit 2
fail=0
want() { # <case> <rc> <grep text>
  out=$(bash scripts/check/runs_table_check.sh .); rc=$?
  { [ $rc = "$2" ] && echo "$out" | grep -q "$3"; } || { echo "FAIL: $1 (rc=$rc)"; echo "$out"; fail=1; }
}
printf '| run id | exit |\n| --- | --- |\n| a | 0 \\| x |\r\n\n| b | 1 |\n' > docs/runs.md; want "whole rows, a CRLF and a blank line pass" 0 'ok'
printf '| a | 0 |\n| b | head\nline | 1 |\n' > docs/runs.md; want "a row split by a newline fails" 1 '^2: '
printf '| a | 0 |\n+| b | 1 |\n' > docs/runs.md; want "a row pasted with a diff + fails" 1 '^2: +|'
printf '| run id | exit |\n| --- | --- |\n| a | grep x | y |\n' > docs/runs.md; want "an unescaped | in a cell fails" 1 '^3: 3 cells'
printf '| run id | exit |\n| --- | --- |\n| a |\n' > docs/runs.md; want "a row short of cells fails" 1 '^3: 1 cells'
[ $fail = 0 ] && echo "runs_table_check_check: ok"
exit $fail
