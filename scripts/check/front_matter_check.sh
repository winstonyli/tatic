#!/bin/bash
# front_matter_check.sh [root]: every tracked spec and plan (docs/superpowers/{specs,plans}/*.md) opens with front matter whose
# status is draft, active, done or "superseded-by: <file>" (CLAUDE.md), and a superseded-by file exists.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
# One awk over every file prints `file<TAB>n` (line 1 is not `---`) or `file<TAB>s:<status>` (the first `status:`
# before the closing `---`, empty if none or never closed). An empty file has no line 1, so awk prints nothing for it:
# the file list is compared.
files=$(tracked 'docs/superpowers/specs/*.md' 'docs/superpowers/plans/*.md' | tr '\0' '\n')
seen=$(printf '%s\n' "$files" | tr '\n' '\0' | xargs -0 -r awk '
  function emit() { if (f != "") print f "\t" (fm ? "s:" (shut ? st : "") : "n"); f = "" }
  FNR == 1 { emit(); f = FILENAME; st = ""; shut = 0; gsub(/\r/, ""); fm = ($0 == "---"); if (!fm) { emit(); nextfile } next }
  { gsub(/\r/, "") }
  $0 == "---" { shut = 1; emit(); nextfile }
  /^status:/ && st == "" { st = $0; sub(/^status: */, "", st) }
  END { emit() }')
bad=$({
  while IFS= read -r l; do
    [ -n "$l" ] || continue
    f=${l%%$'\t'*}; s=${l#*$'\t'}
    [ "$s" != n ] || { echo "$f: no front matter"; continue; }
    s=${s#s:}
    case $s in
      draft|active|done) ;;
      '"superseded-by: '*'"') t=${s#'"superseded-by: '}; t=${t%'"'}; [ -f "$(dirname "$f")/$t" ] || [ -f "$t" ] || echo "$f: superseded by a missing file: $t" ;;
      *) echo "$f: bad status: ${s:-none}" ;;
    esac
  done <<< "$seen"
  LC_ALL=C comm -23 <(printf '%s\n' "$files" | LC_ALL=C sort) <(printf '%s\n' "$seen" | cut -f1 | LC_ALL=C sort) | grep . | sed 's/$/: no front matter/'
})
[ -z "$bad" ] || { echo "front_matter_check:"; echo "$bad"; exit 1; }
echo "front_matter_check: ok"
