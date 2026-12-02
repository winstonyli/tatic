#!/bin/bash
# surface_check.sh [root]: the source text is the prefix text of docs/syntax.md, and the old infix syntax is gone
# (CLAUDE.md). A violation is a line of README.md or docs/*.md (not docs/runs.md, whose cells hold Windows paths;
# dated records live in subfolders and stay as written) with a backslash lambda and its name list (`\x y. `) or a
# `rec NAME .. =`. No allowlist: a legitimate prose hit gets a surface_check_check.sh row and a tighter pattern.
cd "${1:-$(dirname "$0")/../..}" || exit 2
files="README.md $(ls docs/*.md | grep -v '^docs/runs\.md$')"
# shellcheck disable=SC2086
bad=$(LC_ALL=C grep -nE '[\][a-z_][a-z0-9_ ]*\. |(^|[^a-z_])rec [a-z_][a-z0-9_]*( [a-z_][a-z0-9_]*)* =' $files)
[ -z "$bad" ] || { echo "surface_check: old surface syntax; write the prefix text (docs/syntax.md)"; echo "$bad"; exit 1; }
echo "surface_check: ok"
