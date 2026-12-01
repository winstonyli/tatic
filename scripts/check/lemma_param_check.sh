#!/bin/bash
# lemma_param_check.sh [root]: no tracked .rs file under crates/church-bv/ uses the kernel's scope API (`.open()`, `.bind(`,
# `.abandon(`, `Binder::`, `check_open`, `Scope`): a lemma is a table entry (`Lemmas::prove`), never a `Free` parameter
# (CLAUDE.md). No allowlist.
cd "${1:-$(dirname "$0")/../..}" || exit 2
bad=$(git ls-files 'crates/church-bv/*.rs' | xargs -r grep -nE '\.open\(\)|\.bind\(|\.abandon\(|Binder::|check_open|\bScope\b' /dev/null)
[ -z "$bad" ] || { echo "lemma_param_check: church-bv keeps lemmas in its table (Lemmas::prove), not in scopes"; echo "$bad"; exit 1; }
echo "lemma_param_check: ok"
