#!/usr/bin/env bash
# all_test.sh: all.sh passes a tree of passing guards, and fails on a failing guard, on a guard with no test and, with
# --tests, on a failing guard test (throwaway directory; all.sh needs no git).
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir -p "$t/scripts/check" && cp "$here/all.sh" "$t/scripts/check/" && cd "$t/scripts/check" || exit 2
sh_file() { printf '#!/usr/bin/env bash\n%s\n' "$2" > "$1"; }
sh_file a_check.sh 'echo "a: ok"'; sh_file a_check_check.sh 'exit 0'
fail=0
want() { # <case> <rc> <grep text> <all.sh args...>
  local name=$1 rc_want=$2 text=$3; shift 3
  out=$(bash "$t/scripts/check/all.sh" "$@" "$t"); rc=$?
  { [ $rc = "$rc_want" ] && echo "$out" | grep -q "$text"; } || { echo "FAIL: $name (rc=$rc)"; echo "$out"; fail=1; }
}
want "a passing guard with a test passes" 0 'all: ok'
want "its test passes" 0 'all: ok' --tests
sh_file b_check.sh 'echo "b: ok"'
want "a guard with no test fails" 1 'b_check.sh has no b_check_check.sh test'
want "and fails under --tests too" 1 'b_check.sh(no test)' --tests
sh_file b_check_check.sh 'echo "b test broke"; exit 1'
want "a guard with a failing test passes the guard run" 0 'all: ok'
want "a failing guard test fails --tests" 1 'failed: b_check_check.sh' --tests
sh_file a_check.sh 'echo "a: offender x.rs"; exit 1'
want "a failing guard fails, with its output" 1 'offender x.rs'
want "a failing guard is named" 1 'failed: a_check.sh'
[ $fail = 0 ] && echo "all_test: ok"
exit $fail
