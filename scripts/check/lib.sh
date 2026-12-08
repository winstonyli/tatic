# lib.sh: sourced, never run, by the guard tests (*_check_check.sh, all_test.sh) and by the two guards that filter out
# test code. It is named so that all.sh reads it as neither a guard nor a test.
#   Tests:  . "$(dirname "$0")/lib.sh"; then either `repo <guard.sh>` (a throwaway git repo in $t, cwd there, holding
#   scripts/check/<guard.sh> and lib.sh) or `tmp` (just $t), set `guard=(<command>)` if it is not the one `repo` sets,
#   call `want <case> <rc> <grep text> [args for the guard]` per case, and end with `finish`. `fails` is what `want`
#   calls, for a case whose condition is more than one exit code and one grep.
#   Guards: `git ls-files ... | not_test_code`.
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
fail=0
tmp() { t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT; }
repo() { # <guard.sh>: the guard under test, run as `bash scripts/check/<guard.sh> .`
  tmp && mkdir -p "$t/scripts/check" && cp "$here/$1" "$here/lib.sh" "$t/scripts/check/" || exit 2
  cd "$t" && git init -q . && git config user.email a@b && git config user.name t && git config core.autocrlf false
  guard=(bash "scripts/check/$1" .)
}
fails() { # <case> <rc> <output>
  echo "FAIL: $1 (rc=$2)"; echo "$3"; fail=1
}
want() { # <case> <rc> <grep text> [args for the guard]
  local out rc
  out=$("${guard[@]}" "${@:4}" 2>&1); rc=$?
  { [ $rc = "$2" ] && echo "$out" | grep -q "$3"; } || fails "$1" $rc "$out"
}
finish() { [ $fail = 0 ] && echo "$(basename "$0" .sh): ok"; exit $fail; }
test_path='(^|/)tests(/|\.rs$)|_tests\.rs$|/testing/'
not_test_code() { grep -vE "$test_path"; }
