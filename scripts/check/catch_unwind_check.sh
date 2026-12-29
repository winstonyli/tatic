#!/bin/bash
# catch_unwind_check.sh [root]: no tracked .rs file under crates/ outside test code (tests/ directories, tests.rs,
# *_tests.rs, testing/, and column-0 #[cfg(test)] or #[test] items, whatever other cfg they carry; the filter is
# catch_unwind_sites.pl) calls catch_unwind unless scripts/check/catch_unwind_allowlist.txt lists it, and every listed
# file still does (the list only shrinks); and no Cargo.toml or .cargo/ file at any depth sets panic to abort (either quote,
# any case, the -C flag or a CARGO_PROFILE_*_PANIC env entry). The kernel's work cap unwinds (tatic_kernel::within_work,
# decision g1).
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
list=scripts/check/catch_unwind_allowlist.txt
allowed=$(sed -e 's/#.*//' -e 's/[[:space:]]*$//' "$list" | grep -v '^$' | sort)
found=$(git ls-files 'crates/*.rs' | not_test_code | xargs -r perl scripts/check/catch_unwind_sites.pl | sort)
new=$(comm -13 <(echo "$allowed") <(echo "$found") | grep -v '^$')
gone=$(comm -23 <(echo "$allowed") <(echo "$found") | grep -v '^$')
[ -z "$new" ] || { echo "catch_unwind_check: catch_unwind outside test code and the allowlist ($list):"; echo "$new"; exit 1; }
[ -z "$gone" ] || { echo "catch_unwind_check: listed but no longer calls catch_unwind; remove it from $list:"; echo "$gone"; exit 1; }
abort=$(git ls-files | grep -E '(^|/)Cargo\.toml$|(^|/)\.cargo/' | xargs -r grep -niE "panic *= *[\"']abort|panic=abort|_PANIC *= *[\"']abort" /dev/null)
[ -z "$abort" ] || { echo "catch_unwind_check: the kernel's work cap needs unwinding, so no profile may abort on panic:"; echo "$abort"; exit 1; }
echo "catch_unwind_check: ok"
