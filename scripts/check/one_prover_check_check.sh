#!/usr/bin/env bash
# one_prover_check_check.sh: one_prover_check.sh passes CHECK_STACK, test code, gate.rs, gate/, other crates and a clean tree, and fails on any other tatic_kernel or tatic_wasm::encoding path under crates/tatic/src/ (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo one_prover_check.sh
mkdir -p crates/tatic/src/gate crates/tatic/src/jit/tests crates/tatic/src/testing crates/church-bv/src
printf 'fn main() {}\n' > crates/tatic/src/lib.rs
git add -A && git commit -qm x
want "a clean tree passes" 0 'ok'
printf 'let s = tatic_kernel::CHECK_STACK;\nuse tatic_kernel::CHECK_STACK;\n' > crates/tatic/src/lib.rs
printf 'let p = tatic_kernel::check_in(a, b);\nuse tatic_kernel::{check_in, Expr};\n' > crates/tatic/src/gate.rs
printf 'use tatic_kernel::Globals;\n' > crates/tatic/src/gate/reach.rs
printf 'use tatic_kernel::Globals;\n' > crates/tatic/src/jit/tests.rs
printf 'use tatic_kernel::Globals;\n' > crates/tatic/src/jit/tests/a.rs
printf 'use tatic_kernel::Globals;\n' > crates/tatic/src/jit/shape_tests.rs
printf 'use tatic_kernel::Globals;\n' > crates/tatic/src/testing/b.rs
printf 'use tatic_kernel::Globals;\n' > crates/church-bv/src/lib.rs
git add -A && git commit -qm y
want "CHECK_STACK, gate, test code and other crates pass" 0 'ok'
for line in 'let p = tatic_kernel::check_in(a, b);' 'use tatic_kernel::{CHECK_STACK, check_in};' 'use tatic_kernel as kernel;' 'let x = tatic_kernel::CHECK_STACK + tatic_kernel::typecheck(e);' 'tatic_kernel::CHECK_STACKS' 'let ok = tatic_wasm::encoding::holds(&p, &st).is_ok();' 'use tatic_wasm::{encoding::holds};' 'use tatic_wasm::{machine,'; do
  printf '%s\n' "$line" > crates/tatic/src/jit.rs; git add -A; want "$line fails" 1 'jit.rs:1:'
done
printf 'let p = tatic_kernel::check_in(a, b);\n' > crates/tatic/src/jit.rs; git add -A; git rm -q --cached crates/tatic/src/jit.rs; want "an untracked file is not read" 0 'ok'
finish
