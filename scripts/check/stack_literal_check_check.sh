#!/usr/bin/env bash
# stack_literal_check_check.sh: stack_literal_check.sh passes the named constant and other sizes, and fails on each spelling of 256 MB (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo stack_literal_check.sh
mkdir -p crates/a/src/deep docs
f=crates/a/src/deep/x.rs
printf 'b.stack_size(tatic_kernel::CHECK_STACK);\nb.stack_size(2 << 20);\nb.stack_size(1256 << 200);\n' > crates/a/src/lib.rs; printf 'a 256 << 20 stack\n' > docs/a.md
git add -A && git commit -qm x
want "the constant, other sizes and docs pass" 0 'ok'
for lit in '256 << 20' '256<<20' '256 * 1024 * 1024' '268435456' '268_435_456'; do
  printf 'b.stack_size(%s);\n' "$lit" > $f; git add -A; want "$lit fails" 1 "x.rs:1:"
done
printf 'b.stack_size(256 << 20);\n' > $f; git add -A; git rm -q --cached $f; want "an untracked file is not read" 0 'ok'
finish
