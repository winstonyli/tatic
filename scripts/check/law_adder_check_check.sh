#!/usr/bin/env bash
# law_adder_check_check.sh: law_adder_check.sh passes the adder's name in spec_check.rs, gate/law.rs, test code and a clean tree, and fails on it in any other tracked crates/ .rs file (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo law_adder_check.sh
mkdir -p crates/tatic/src/verify crates/tatic/src/gate/law crates/tatic/src/jit/specialise crates/tatic/src/testing crates/church-bv/src
printf 'fn main() {}\n' > crates/tatic/src/lib.rs
git add -A && git commit -qm x
want "a clean tree passes" 0 'ok'
for f in crates/tatic/src/verify/spec_check.rs crates/tatic/src/gate/law.rs crates/tatic/src/gate/law/tests.rs crates/tatic/src/jit/specialise/tests.rs crates/tatic/src/testing/x.rs; do
  printf 'laws.add_checked_law(&s, l, r);\n' > "$f"
done
git add -A && git commit -qm y
want "spec_check.rs, gate/law.rs and test code pass" 0 'ok'
for f in crates/tatic/src/gate/reach.rs crates/tatic/src/gate.rs crates/tatic/src/jit/specialise.rs crates/tatic/src/jit.rs crates/church-bv/src/lib.rs; do
  printf 'laws.add_checked_law(&s, l, r);\n' > "$f"; git add -A; want "$f fails" 1 "$f:1:"
  git rm -qf --cached "$f"; rm "$f"
done
printf 'laws.add_checked_laws(&s, l, r);\n' > crates/tatic/src/jit.rs; git add -A; want "another word passes" 0 'ok'
printf '/// See add_checked_law.\n' > crates/tatic/src/jit.rs; git add -A; want "a comment fails" 1 'jit.rs:1:'
git rm -q --cached crates/tatic/src/jit.rs; want "an untracked file is not read" 0 'ok'
finish
