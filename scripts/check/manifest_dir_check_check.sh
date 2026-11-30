#!/usr/bin/env bash
# manifest_dir_check_check.sh: manifest_dir_check.sh passes the manifest dir under #[cfg(test)] and in test files, and
# fails on it in other code (throwaway git repo).
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir -p "$t/scripts/check" "$t/crates/a/src" "$t/crates/a/tests" && cp "$here/manifest_dir_check.sh" "$t/scripts/check/"
cd "$t" && git init -q . && git config user.email a@b && git config user.name t
m='std::path::Path::new(env!("CARGO_MANIFEST_DIR"))'
printf '#[cfg(test)]\npub fn crate_dir() -> &'"'"'static std::path::Path {\n    %s\n}\n' "$m" > crates/a/src/lib.rs
printf 'fn f() { let _ = %s; }\n' "$m" > crates/a/tests/golden.rs
git add -A && git commit -qm x
fail=0
want() { # <case> <rc> <grep text>
  out=$(bash scripts/check/manifest_dir_check.sh .); rc=$?
  { [ $rc = "$2" ] && echo "$out" | grep -q "$3"; } || { echo "FAIL: $1 (rc=$rc)"; echo "$out"; fail=1; }
}
want "under #[cfg(test)] and in a test file pass" 0 'ok'
printf 'pub fn data() -> std::path::PathBuf {\n    %s.join("data")\n}\n' "$m" > crates/a/src/data.rs; git add -A
want "a reader outside test code fails" 1 'crates/a/src/data.rs:2'
printf '#[cfg(test)]\nmod t {}\n\n\n\nfn g() { let _ = %s; }\n' "$m" > crates/a/src/data.rs; git add -A
want "a #[cfg(test)] far above does not cover it" 1 'crates/a/src/data.rs:6'
[ $fail = 0 ] && echo "manifest_dir_check_check: ok"
exit $fail
