#!/usr/bin/env bash
# test_placement_check.sh [root]: in a tracked .rs file that is not a test file, the top-level test-only items (those
# carrying `#[test]` or `#[cfg(test)]`, and `mod *tests { }` blocks), counted from their first attribute line to their
# closing column-0 brace (or the `;` of a one-line item), sum to under LIMIT lines; the rest goes to `foo/tests.rs`
# (`foo/tests/` once it splits). Exit 1 listing the offenders. Known limit: a column-0 `}` or `]` inside a raw string
# closes its item early.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
LIMIT=300
out=$(git ls-files '*.rs' | tr -d '\r' | not_test_code | grep -vE '(^|/)benches/' | xargs awk -v lim=$LIMIT '
  function flush() { if (file != "" && total >= lim) printf "%d lines of test-only items in %s; move them to a tests.rs\n", total, file }
  FNR == 1 { flush(); file = FILENAME; total = 0; run = 0; open = 0 }
  { sub(/\r$/, "") }
  open { if ($0 ~ /^[}\]]|^\).*;[ \t]*$/) { if (test) total += FNR - run + 1; open = run = 0 } next }
  /^#\[/ { if (!run) { run = FNR; test = 0 } if ($0 ~ /^#\[(cfg\((all\()?test[,)]|test\])/) test = 1
    while (sub(/^#\[[^\]]*\][ \t]*/, "")) {}
    if ($0 == "" || $0 ~ /^\/\//) next }
  run && /^\/\// { next }
  /^[^ \t\/}\])]/ {
    if (!run && /^(pub(\([a-z]+\))? )?mod ([A-Za-z_]*_)?tests? *\{/) { run = FNR; test = 1 }
    if (!run) next
    if (/[;}][ \t]*$/) { if (test) total += FNR - run + 1; run = 0 } else open = 1
  }
  END { flush() }
')
[ -z "$out" ] && { echo "test_placement_check: ok"; exit 0; }
echo "$out"; exit 1
