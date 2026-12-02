#!/usr/bin/env bash
# surface_check_check.sh: surface_check.sh passes prefix text, fails on a backslash lambda or `rec NAME .. =` in README.md or docs/*.md, and skips docs/runs.md and docs subfolders (temp root).
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
fail=0
mkdir -p "$t/docs/sub"
want() { # <case> <rc> <grep text>
  out=$(bash "$here/surface_check.sh" "$t"); rc=$?
  { [ $rc = "$2" ] && echo "$out" | grep -qF "$3"; } || { echo "FAIL: $1 (rc=$rc)"; echo "$out"; fail=1; }
}
put() { # <file> <line>..: one line per argument, written as given
  f="$t/$1"; shift; printf '%s\n' "$@" > "$f"
}
put README.md '(rec f (n) n)'
put docs/a.md 'text' '(lam (x y) (add x y)) and (let (x 5) x)'
want "prefix text passes" 0 "surface_check: ok"
put docs/a.md 'text' '`\x y. x` is a lambda'
want "a backslash lambda fails" 1 "docs/a.md:2"
put docs/a.md 'a path %LOCALAPPDATA%\claude-runs\tatic and a record recorded = 1' 'a word ending in rec: prec f n = 1'
want "a Windows path and a word ending in rec pass" 0 "surface_check: ok"
put README.md 'rec f n = n'
want "rec NAME .. = fails" 1 "README.md:1"
put README.md '(rec f (n) n)'
put docs/runs.md '`\x. x` and rec f n = n'
put docs/sub/b.md '`\x. x` and rec f n = n'
want "docs/runs.md and docs subfolders are not scanned" 0 "surface_check: ok"
[ $fail = 0 ] && echo "surface_check_check: ok"
exit $fail
