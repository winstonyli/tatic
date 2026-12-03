#!/usr/bin/env bash
# all_test.sh: all.sh passes a tree of passing guards, and fails on a failing guard, on a guard with no test and, with
# --tests, on a failing guard test (throwaway directory; all.sh needs no git).
. "$(dirname "$0")/lib.sh"; repo all.sh; cd scripts/check && guard=(bash all.sh) || exit 2
sh_file() { printf '#!/usr/bin/env bash\n%s\n' "$2" > "$1"; }
sh_file a_check.sh 'echo "a: ok"'; sh_file a_check_check.sh 'exit 0'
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
finish
