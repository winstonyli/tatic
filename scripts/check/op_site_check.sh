#!/bin/bash
# op_site_check.sh [root]: a tracked .rs file under crates/church-bv/ outside test code (tests/ directories, tests.rs,
# *_tests.rs, testing/, and column-0 #[cfg(test)] or #[test] items) names church-bv's operator constants (the
# `pub const NAME: usize = N;` lines of rewrite/term.rs) in `Node::Op(..)` patterns, `matches!` tests and
# `[..].contains(&` lists no more often than scripts/check/op_site_allowlist.txt says for it (`<count> <path>` rows; a
# file with a lower count must have its row lowered, so the list only shrinks). No tracked .rs file under crates/church-bv/, test code included, holds a numeric operator id
# (`OP_INFO[<digit>`, `Node::Op(<digit>`, `op(<digit>`). A gate is one row of OP_INFO for the sites this counts; bare constants in
# match arms and `==` tests, and construction lists, are not counted (PARKED.md). The counter is op_site_count.pl.
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
list=scripts/check/op_site_allowlist.txt
names=$(sed -n 's/^pub const \([A-Z0-9_]*\): usize = [0-9]*;.*/\1/p' crates/church-bv/src/rewrite/term.rs | paste -sd'|')
[ -n "$names" ] || { echo "op_site_check: no operator constants in crates/church-bv/src/rewrite/term.rs"; exit 1; }
files=$(git ls-files 'crates/church-bv/*.rs')
found=$(echo "$files" | not_test_code | xargs -r perl scripts/check/op_site_count.pl "$names") || exit 2
tests=$(echo "$files" | grep -E "$test_path" | xargs -r perl scripts/check/op_site_count.pl "$names") || exit 2
numeric=$(printf '%s\n%s\n' "$found" "$tests" | sed -n 's/^numeric //p')
[ -z "$numeric" ] || { echo "op_site_check: a numeric operator id (name the constant, or read the row):"; echo "$numeric"; exit 1; }
bad=$(join -a1 -a2 -e0 -o 0,1.2,2.2 \
  <(echo "$found" | awk '$1 == "site" { print $3, $2 }' | sort) \
  <(sed -e 's/#.*//' -e 's/[[:space:]]*$//' "$list" | awk 'NF == 2 { print $2, $1 }' | sort) |
  awk '$2 > $3 { print $1 " has " $2 " operator sites, the allowlist allows " $3 ": read the row (OP_INFO) instead" }
       $2 < $3 { print $1 " has " $2 " operator sites: lower its entry of " $3 " (the list only shrinks)" }')
[ -z "$bad" ] || { echo "op_site_check: operator sites against $list:"; echo "$bad"; exit 1; }
echo "op_site_check: ok"
