#!/usr/bin/env bash
# all_test.sh: all.sh passes a tree of passing guards, and fails on a failing guard, on a guard with no test, on a
# guard that forks per tracked file and, with --tests, on a failing guard test (throwaway directory; no git needed).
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
sh_file c_check.sh $'git ls-files |\n  while read -r f; do :; done'; sh_file c_check_check.sh 'exit 0'
want "a guard that reads each tracked file in a while loop fails" 1 'c_check.sh forks per tracked file'
want "and is named, under --tests too" 1 'failed: c_check.sh(per-file loop)' --tests
sh_file c_check.sh $'git ls-files | xargs -r awk 1\nwhile read -r f; do :; done < /dev/null'
want "a loop that does not read the file list passes" 0 'all: ok'
rm c_check.sh c_check_check.sh
sh_file a_check.sh 'echo "a: offender x.rs"; exit 1'
want "a failing guard fails, with its output" 1 'offender x.rs'
want "a failing guard is named" 1 'failed: a_check.sh'
finish
