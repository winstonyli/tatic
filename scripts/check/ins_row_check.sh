#!/bin/bash
# ins_row_check.sh [root]: a table row instruction is built by `Ins::at`, `Ins::row`, `Ins::get`, `Ins::set` and
# `Ins::konst` (crates/tatic-wasm/src/machine.rs), the one home. A tracked crates/ .rs file other than machine.rs
# fails on an `Ins::Row { .. }` that builds a value (a literal row, or the body of a local builder: any function or
# closure that builds one spells it), test code included; one that is a pattern (ins_row_sites.pl: after `let`,
# `if let`, `while let` or `@`, before `=>`, `|`, `=` or an `if` guard, or in `matches!(..., HERE)`) does not. No allowlist.
# It cannot see a row built through a path other than `Ins::Row {` (`Self::Row {` inside an `impl Ins`, a `use`
# alias, a macro body), a construction that looks like a pattern by those rules, or machine.rs itself (exempt whole).
. "$(dirname "$0")/lib.sh"
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git ls-files 'crates/*.rs' | grep -v '^crates/tatic-wasm/src/machine\.rs$' | xargs -r perl scripts/check/ins_row_sites.pl) || exit 2
[ -z "$bad" ] || { echo "ins_row_check: an Ins::Row literal builds a row (use Ins::at, Ins::row, Ins::get, Ins::set or Ins::konst):"; echo "$bad"; exit 1; }
echo "ins_row_check: ok"
