#!/usr/bin/env bash
# size_check.sh [root]: no tracked .rs file is over LIMIT lines (no allowlist: split the file). Exit 1 listing the offenders.
cd "${1:-$(dirname "$0")/../..}" || exit 2
LIMIT=1000
bad=0
while read -r n p; do
  [ "$p" = total ] && continue
  [ "$n" -gt "$LIMIT" ] && { echo "over $LIMIT: $p ($n lines); split it"; bad=1; }
done < <(git ls-files '*.rs' | xargs wc -l)
[ $bad -eq 0 ] && echo "size_check: ok"
exit $bad
