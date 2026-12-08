#!/usr/bin/env bash
# op_site_check_check.sh: op_site_check.sh counts operator names in Node::Op patterns, matches! tests and contains lists outside test code, against its allowlist, and fails on numeric operator ids, test code included; every case runs with LF and with CRLF files (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo op_site_check.sh
cp "$here/op_site_count.pl" scripts/check/
src=crates/church-bv/src
mkdir -p $src/rewrite $src/foo crates/other/src
printf 'pub const ADD: usize = 0;\npub const XOR: usize = 3;\n' > $src/rewrite/term.rs
a=$src/a.rs
# cas <case> <rc> <grep text> <allowlist rows> <file> <content>: the one file besides term.rs, then the same with CRLF
cas() {
  rm -f $src/a.rs $src/foo/tests.rs crates/other/src/a.rs
  printf '# sites\n%s' "$4" > scripts/check/op_site_allowlist.txt
  printf '%s\n' "$6" > "$5"; git add -A; want "$1" "$2" "$3"
  printf '# sites\n%s' "$4" | sed 's/$/\r/' > scripts/check/op_site_allowlist.txt
  printf '%s\n' "$6" | sed 's/$/\r/' > "$5"; git add -A; want "$1 (CRLF)" "$2" "$3"
}
hit='fn f(t: T) { match t { Node::Op(ADD | XOR, ..) => {} } }'
cas "a clean file passes" 0 'ok' '' $a 'fn f() {}'
cas "an unlisted file fails" 1 'a.rs has 2' '' $a "$hit"
cas "listed at its count passes" 0 'ok' "2 $a"$'\n' $a "$hit"
cas "listed above its count fails" 1 'lower' "3 $a"$'\n' $a "$hit"
cas "listed below its count fails" 1 'a.rs has 2' "1 $a"$'\n' $a "$hit"
cas "a listed file with no site fails" 1 'lower' "2 $a"$'\n' $a 'fn f() {}'
cas "a bound list counts each name" 1 'a.rs has 2' '' $a 'fn f() { if let Node::Op(o @ (ADD | XOR), ..) = t {} }'
cas "matches! on a Node::Op counts once" 1 'a.rs has 1 ' '' $a 'fn f() { matches!(*t.node(), Node::Op(ADD, ..)); }'
cas "matches! on a bare list counts" 1 'a.rs has 2' '' $a 'fn f() { matches!(o, ADD | XOR); }'
cas "a contains list counts" 1 'a.rs has 2' '' $a 'fn f() { [ADD, XOR].contains(&o); }'
cas "an inequality and a bare arm do not count" 0 'ok' '' $a 'fn f() { if o != ADD { match o { ADD | XOR => {} } } }'
cas "a constructor does not count" 0 'ok' '' $a 'fn f() { Term::op(XOR, a, b); }'
cas "a construction list does not count" 0 'ok' '' $a 'const OPS: [usize; 2] = [ADD, XOR];'
cas "a comment does not count" 0 'ok' '' $a '// Node::Op(ADD, ..) and OP_INFO[3]'
cas "a later argument does not count" 0 'ok' '' $a 'fn f() { if let Node::Op(o, ADD, XOR) = t {} }'
cas "OP_INFO at a number fails" 1 'a.rs:1' '' $a 'fn f() { OP_INFO[3].name; }'
cas "Node::Op at a number fails" 1 'a.rs:2' '' $a $'fn f() {\n if let Node::Op(1, ..) = t {} }'
cas "a constructor at a number fails" 1 'numeric' '' $a 'fn f() { Term::op(3, a, b); let g = op(0, a, b); }'
cas "a bound numeric range fails" 1 'numeric' '' $a 'fn f() { if let Node::Op(o @ 1..=3, ..) = t {} }'
cas "a cfg(test) module is skipped" 0 'ok' '' $a $'#[cfg(test)]\nmod tests {\n    fn g() { let x = 1; let y = 2; }\n    '"$hit"$'\n}'
cas "a cfg(test) fn with statements is skipped" 0 'ok' '' $a $'#[cfg(test)]\nfn g(t: T) {\n    let x = 1;\n    matches!(t, Node::Op(ADD, ..));\n}'
cas "a one-line cfg(test) fn ends at its brace" 1 'a.rs has 2' '' $a $'#[cfg(test)]\nfn g() {}\n'"$hit"
cas "a ; inside a test fn's array type is not its end" 0 'ok' '' $a $'#[cfg(test)]\nfn g(x: [u8; 2]) { matches!(o, ADD); }'
cas "a tests.rs file is skipped" 0 'ok' '' $src/foo/tests.rs "$hit"
cas "a number in a tests.rs file fails" 1 'numeric' '' $src/foo/tests.rs 'fn f() { op(3, a, b); }'
cas "a number in a cfg(test) module fails" 1 'a.rs:3' '' $a $'#[cfg(test)]
mod tests {
    fn g() { op(3, a, b); }
}'
cas "another crate is skipped" 0 'ok' '' crates/other/src/a.rs "$hit"
cas "an indented cfg(test) method skips nothing" 1 'a.rs has 2' '' $a $'impl T {\n    #[cfg(test)]\n    fn g(&self) {}\n    '"$hit"$'\n}'
cas "a cfg(test) type ends at its ;" 1 'a.rs has 2' '' $a $'#[cfg(test)]\ntype X = [u8; 2];\n'"$hit"
cas "a cfg(test) const ends at its ;" 1 'a.rs has 2' '' $a $'#[cfg(test)]\nconst C: usize = 1;\n'"$hit"
finish
