#!/usr/bin/env bash
# Checks the doc-to-doc cites that tour_check.sh does not: section and § cites to docs/tier-cycle/ and docs/related-work/
# (cite_check.pl), then backticked repo paths that no longer exist (path_cite_check.pl). Exit 1 if any finds a broken
# cite. The TOUR path#symbol cites are tour_check.sh's, which all.sh runs. Run before moving, splitting or deleting a
# cited file.
cd "$(dirname "$0")/../.." || exit 2
rc=0
perl scripts/check/cite_check.pl . || rc=1
perl scripts/check/path_cite_check.pl . || rc=1
exit $rc
