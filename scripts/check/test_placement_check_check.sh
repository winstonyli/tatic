#!/usr/bin/env bash
# test_placement_check_check.sh: test_placement_check.sh counts the top-level test-only items of a non-test file (a throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo test_placement_check.sh
body() { seq 1 "$1" | sed 's/^/    \/\/ /'; }
blk() { printf 'fn f() {}\n#[cfg(test)]\nmod %s {\n' "$1"; body "$2"; printf '}\n'; }   # $2 + 3 lines
flat() { local i; for ((i = 0; i < $2 / 10; i++)); do printf '%s\nfn t%d() {\n' "$1" $i; body 7; printf '}\n'; done      # $2 lines of ten-line items
  [ $(($2 % 10)) = 0 ] || { printf '%s\nfn r() {\n' "$1"; body $(($2 % 10 - 3)); printf '}\n'; }; }
blk tests 100 > small.rs; blk tests 296 > edge.rs
git add -A && git commit -qm x
want "short blocks pass" 0 'ok'
blk tests 297 > edge.rs; git add -A; want "a block of exactly 300 lines (its attribute counted) fails" 1 'edge.rs'
blk stats_tests 400 > edge.rs; git add -A; want "a long mod *_tests block fails" 1 'edge.rs'
blk tests 400 | sed 's/^mod /    mod /;s/^}/    }/' > edge.rs; git add -A; want "a nested block is not top-level" 0 'ok'
flat '#[test]' 299 > edge.rs; git add -A; want "flat tests summing to 299 pass" 0 'ok'
flat '#[test]' 300 > edge.rs; git add -A; want "flat tests summing to 300 fail" 1 'edge.rs'
flat '#[cfg(test)]' 300 > edge.rs; git add -A; want "cfg(test) fns count" 1 'edge.rs'
flat '#[test]
#[ignore]' 300 > edge.rs; git add -A; want "a stacked attribute counts" 1 'edge.rs'
{ flat '#[test]' 200; flat '#[cfg(test)]' 100; } > edge.rs; git add -A; want "tests and cfg(test) items sum" 1 'edge.rs'
{ flat '#[test]' 200; flat '' 500; } > edge.rs; git add -A; want "items without a test attribute are not counted" 0 'ok'
for i in $(seq 150); do printf '#[cfg(test)]\nconst A%d: u8 = 0;\n' $i; done > edge.rs; git add -A; want "one-line cfg(test) items count" 1 'edge.rs'
for i in $(seq 149); do printf '#[cfg(test)]\nconst A%d: u8 = 0;\n' $i; done > edge.rs; git add -A; want "one-line cfg(test) items below the limit pass" 0 'ok'
{ printf '#[derive(Debug)]\n#[cfg(test)]\nstruct S {\n'; body 292; printf '}\n#[cfg(test)]\nimpl S {\n    fn f() {}\n}\n'; } > edge.rs; git add -A
want "an item counts from its first stacked attribute, an impl block counts" 1 'edge.rs'
{ printf '#[test]\nfn t() {\n'; body 290; printf '}\n#[derive(Debug)]\nstruct S {\n'; body 400; printf '}\n'; } > edge.rs; git add -A
want "a test and a long non-test item below the limit pass" 0 'ok'
{ printf '#[cfg(test)] use std::fmt;\nfn helper() {\n'; body 400; printf '}\n'; } > edge.rs; git add -A
want "an item on its attribute's line ends there" 0 'ok'
{ printf '#[cfg(test)]\nfn h<T>(\n    x: T,\n) -> T\nwhere\n    T: Clone,\n{\n'; body 400; printf '}\n'; } > edge.rs; git add -A
want "a signature over several lines does not end the item" 1 'edge.rs'
{ printf '#[cfg(all(test, windows))]\nfn w() {\n'; body 400; printf '}\n'; } > edge.rs; git add -A; want "cfg(all(test, ..)) counts" 1 'edge.rs'
{ printf 'mod contest {\n'; body 400; printf '}\n'; } > edge.rs; git add -A; want "a module merely ending in test is not counted" 0 'ok'
rm edge.rs; mkdir -p tests benches sub/tests
for f in tests/a.rs tests.rs sub/tests.rs sub/tests/b.rs x_tests.rs sub/testing/c.rs benches/d.rs; do mkdir -p "$(dirname "$f")"; flat '#[test]' 400 > "$f"; done
git add -A; want "test files are not counted" 0 'ok'
flat '#[test]' 400 > sub/mytests.rs; git add -A; want "a file merely ending in tests is counted" 1 'mytests.rs'
finish
