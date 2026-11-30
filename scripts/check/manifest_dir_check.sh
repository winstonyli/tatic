#!/bin/bash
# manifest_dir_check.sh [root]: a release exe reads nothing from its build tree (k1, 2026-11-30: a copied church-bv.exe
# panicked on data/held_lt.txt), so `env!("CARGO_MANIFEST_DIR")` in a tracked .rs file under crates/ appears only in test
# files (tests/ directories, tests.rs, *_tests.rs, testing/) or within three lines after a `#[cfg(test)]`, as church-bv's
# one `crate_dir` does; data the exe needs is baked in (`include_str!`). No allowlist.
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git ls-files 'crates/*.rs' | grep -vE '(^|/)tests(/|\.rs$)|_tests\.rs$|/testing/' | while read -r f; do
  awk -v f="$f" '/^[[:space:]]*#\[cfg\(test\)\]/ { at = NR } /env!\("CARGO_MANIFEST_DIR"\)/ && !(at && NR - at <= 3) { print f ":" NR }' "$f"; done)
[ -z "$bad" ] || { echo "manifest_dir_check: env!(\"CARGO_MANIFEST_DIR\") outside test code (bake the data with include_str!):"; echo "$bad"; exit 1; }
echo "manifest_dir_check: ok"
