#!/usr/bin/env bash
# raw_check_check.sh: raw_check.sh passes a raw( call inside emit_wrapping_div and a lone `fn raw(` definition, and fails on a call in any other function (temp files).
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
fail=0
want() { # <case> <rc> <grep text>
  out=$(bash "$here/raw_check.sh" "$t/f.rs"); rc=$?
  { [ $rc = "$2" ] && echo "$out" | grep -q "$3"; } || { echo "FAIL: $1 (rc=$rc)"; echo "$out"; fail=1; }
}
printf 'fn raw(w: &mut Vec<Ins>, s: &str) {\n    w.push(Ins::Raw(s.to_string()));\n}\n// raw(w, "x") in a comment\n' > "$t/f.rs"
want "only the definition passes" 0 ok
printf 'fn raw(w: &mut Vec<Ins>, s: &str) {}\nfn emit_wrapping_div(cx: &FnCx, w: &mut Vec<Ins>) {\n    raw(w, "i64.eq");\n    raw(&mut e, "i64.div_s");\n}\n' > "$t/f.rs"
want "a call inside emit_wrapping_div passes" 0 ok
printf 'fn emit_wrapping_div() {\n    raw(w, "i64.eq");\n}\nimpl X {\n    fn other_fn(&mut self) {\n        raw(w, "call $alloc");\n    }\n}\n' > "$t/f.rs"
want "a call in another function fails" 1 "f.rs:6: in other_fn"
printf 'fn raw(w: &mut Vec<Ins>, s: &str) {}\nfn other_fn(w: &mut Vec<Ins>) {\n    w.push(Ins::Raw("call $alloc".into()));\n}\n' > "$t/f.rs"
want "an Ins::Raw( built outside raw and emit_wrapping_div fails" 1 "f.rs:3: in other_fn"
printf 'fn emit_wrapping_div() {\n    raw(w, "i64.eq");\n}\n#[cfg(test)]\nmod tests {\n    const X: () = raw(w, "x");\n}\n' > "$t/f.rs"
want "a raw( call in a module after emit_wrapping_div is not attributed to it" 1 "f.rs:6: in (top level)"
[ $fail = 0 ] && echo "raw_check_check: ok"
exit $fail
