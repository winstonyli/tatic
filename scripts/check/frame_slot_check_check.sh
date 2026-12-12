#!/usr/bin/env bash
# frame_slot_check_check.sh: frame_slot_check.sh passes a list or a single name of the two rows and fails on a
# pattern naming both, in either order, test files included (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo frame_slot_check.sh
mkdir -p crates/tatic-wasm/src/machine crates/tatic/tests
printf 'fn f() { let _ = ["local.get", "local.set"]; let _ = Ins::Row { name: "local.get", operand: 0 }; }\n' > crates/tatic-wasm/src/ops.rs
git add -A && git commit -qm x
want "a list and a builder pass" 0 'ok'
printf 'fn f(i: &Ins) { if let Ins::Row { name: "local.get" | "local.set", .. } = i {} }\n' > crates/tatic-wasm/src/machine.rs; git add -A
want "a pattern of both fails" 1 'crates/tatic-wasm/src/machine.rs:1'
git rm -qf crates/tatic-wasm/src/machine.rs
printf 'fn f(n: &str) -> bool { matches!(n, "local.set"|"local.get") }\n' > crates/tatic/tests/t.rs; git add -A
want "the other order in a test file fails" 1 'crates/tatic/tests/t.rs:1'
finish
