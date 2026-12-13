#!/usr/bin/env bash
# ins_row_check_check.sh: ins_row_check.sh passes patterns (let, if let, match arm, alternation, guard, `@`, matches!)
# and machine.rs, and fails on a literal row, a local builder fn or closure, a literal in matches!'s first argument and
# a literal after a `//` comment line that names one (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo ins_row_check.sh
cp "$here/ins_row_sites.pl" scripts/check/
mkdir -p crates/tatic-wasm/src crates/tatic/src
cat > crates/tatic-wasm/src/machine.rs <<'R'
pub fn at(name: &'static str, operand: i64) -> Ins { Ins::Row { name, operand } }
R
cat > crates/tatic/src/ok.rs <<'R'
// a comment naming Ins::Row { name: "x", operand: 0 } and a string "Ins::Row { name: \"y\", operand: 1 }"
fn f(i: &Ins) -> bool {
    let Ins::Row { name, .. } = i else { return false };
    if let Ins::Row { operand, .. } = i { let _ = operand; }
    match i {
        Ins::Row { name: "a", .. } | Ins::Row { name: "b", .. } => {}
        Ins::Row { name: n, operand } if *operand > 0 && *n == "c" => {}
        Some(r @ Ins::Row { .. }) => {}
        _ => {}
    }
    matches!(i, Ins::Row { name: "load", operand: 8 }).then(|| Ins::at("load", 0));
    matches!(w, [Ins::Row { name: "local.get", .. }, Ins::Br])
}
R
git add -A && git commit -qm x
want "patterns and machine.rs pass" 0 'ok'
printf 'fn g() -> Ins { Ins::Row { name: "nop", operand: 0 } }\n' > crates/tatic/src/lit.rs; git add -A
want "a literal row fails" 1 'crates/tatic/src/lit.rs:1'
printf 'fn g() {\n    let get = |i: i64| Ins::Row { name: "local.get", operand: i };\n}\n' > crates/tatic/src/lit.rs; git add -A
want "a local closure builder fails" 1 'crates/tatic/src/lit.rs:2'
printf 'fn row(name: &'"'"'static str) -> Ins {\n    Ins::Row { name, operand: 0 }\n}\n' > crates/tatic/src/lit.rs; git add -A
want "a local fn builder fails" 1 'crates/tatic/src/lit.rs:2'
printf 'fn g() { let _ = matches!(Ins::Row { name: "a", operand: 0 }, _); }\n' > crates/tatic/src/lit.rs; git add -A
want "a literal in matches!'s first argument fails" 1 'crates/tatic/src/lit.rs:1'
printf 'fn g() {\n    // Ins::Row { name: "a", operand: 0 }\n    let _ = Ins::Row { name: "b", operand: 1 };\n}\n' > crates/tatic/src/lit.rs; git add -A
want "a literal after a comment names the right line" 1 'crates/tatic/src/lit.rs:3'
finish
