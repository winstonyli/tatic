#!/bin/bash
# script_header_check.sh [root]: every tracked script under docs/runs/*/scripts/ (.sh .py .ps1 .awk) says what it is in its first
# four lines (a `#` comment other than the shebang, or a docstring), so `grep -m1 -E '^(#[^!]|""")' docs/runs/*/scripts/*` lists them.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
# One awk over every file prints `file<TAB>ok` or `file<TAB>bad`; an empty file has no line 1, so awk prints nothing
# for it and the file list is compared.
files=$(tracked 'docs/runs/*/scripts/*.sh' 'docs/runs/*/scripts/*.py' 'docs/runs/*/scripts/*.ps1' \
  'docs/runs/*/scripts/*.awk' | tr '\0' '\n')
seen=$(printf '%s\n' "$files" | tr '\n' '\0' | xargs -0 -r awk '
  function emit() { if (f != "") print f "\t" (ok ? "ok" : "bad"); f = "" }
  FNR == 1 { emit(); f = FILENAME; ok = 0 }
  FNR <= 4 && /^[[:space:]]*(#[^!]|""")/ { ok = 1; emit(); nextfile }
  FNR == 4 { emit(); nextfile }
  END { emit() }')
bad=$({
  printf '%s\n' "$seen" | awk -F'\t' '$2 == "bad" { print $1 }'
  LC_ALL=C comm -23 <(printf '%s\n' "$files" | LC_ALL=C sort) \
    <(printf '%s\n' "$seen" | cut -f1 | LC_ALL=C sort) | grep .
})
[ -z "$bad" ] || { echo "script_header_check: no header comment in:"; echo "$bad"; exit 1; }
echo "script_header_check: ok"
