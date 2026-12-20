#!/usr/bin/env bash
# ensure_check_check.sh: ensure_check.sh passes the inline spelling in jit/shape.rs and fails on it in any other
# tracked crates/ .rs file, test files included; another error type passes (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo ensure_check.sh
mkdir -p crates/tatic/src/jit crates/tatic/src/gate crates/tatic/tests
c='ok.then_some(()).ok_or(Why::Misfit)'
printf 'fn ensure() { %s }\n' "$c" > crates/tatic/src/jit/shape.rs
printf 'fn f() { (a > 0).then_some(()).ok_or(Unbuilt::Outside)?; }\n' > crates/tatic/src/gate/other.rs
git add -A && git commit -qm x
want "the one home and another error type pass" 0 'ok'
printf 'fn f() { %s }\n' "$c" > crates/tatic/src/gate/reach.rs; git add -A
want "another source file fails" 1 'crates/tatic/src/gate/reach.rs:1'
git rm -qf crates/tatic/src/gate/reach.rs
printf 'fn f() { x.then_some(()).ok_or(if p { Why::Row } else { Why::Kind })?; }\n' > crates/tatic/tests/t.rs; git add -A
want "a test file with a chosen cause fails too" 1 'crates/tatic/tests/t.rs:1'
finish
