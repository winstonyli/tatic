#!/bin/bash
# parked_check.sh [root]: every entry of PARKED.md (a `- **` bullet, to the next blank line, bullet or heading) has a
# `Status:` label, and the text after its last `Status:` has one of the header's words: `parked`, `held for`,
# `decided against`. A compound status such as "(a) parked ...; (b) decided against" passes; "(a) done" or "P1 landed"
# fails. Limit: the match is a bare substring, so "unparked" or "not parked" passes. No allowlist.
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(tr -d '\r' < PARKED.md | awk '
  function end_entry() {
    if (!title) return
    if (!has) print title ": no `Status:` label"
    else if (st !~ /parked|held for|decided against/) print title ": status has none of the set"
    title = ""
  }
  /^(- |#|$)/ { end_entry() }
  /^- \*\*/ { title = substr($0, 1, 70); has = 0; st = "" }
  title {
    if (match($0, /Status:/)) {
      line = $0
      while (match(line, /Status:/)) { has = 1; line = substr(line, RSTART + RLENGTH) }
      st = line; next
    }
    if (has) st = st " " $0
  }
  END { end_entry() }')
[ -z "$bad" ] || { echo "parked_check: PARKED.md entries without a status from the set:"; echo "$bad"; exit 1; }
echo "parked_check: ok"
