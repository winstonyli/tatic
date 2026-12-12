#!/usr/bin/env bash
# row_value_check_check.sh: row_value_check.sh passes `row().value` in lang/term.rs and fails on it in any other
# tracked crates/ .rs file, test files included (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo row_value_check.sh
mkdir -p crates/tatic/src/lang crates/tatic/tests
c='op.row().value.expect("a 2-to-1 row has a value")(64, x, y)'
printf 'fn value() { let _ = %s; }\n' "$c" > crates/tatic/src/lang/term.rs
git add -A && git commit -qm x
want "the one home passes" 0 'ok'
printf 'fn f() { let _ = %s; }\n' "$c" > crates/tatic/src/lang/eval.rs; git add -A
want "another source file fails" 1 'crates/tatic/src/lang/eval.rs:1'
git rm -qf crates/tatic/src/lang/eval.rs
printf 'fn f() { let _ = %s; }\n' "$c" > crates/tatic/tests/t.rs; git add -A
want "a test file fails too" 1 'crates/tatic/tests/t.rs:1'
finish
