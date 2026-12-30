#!/usr/bin/env bash
# manifest_dir_check_check.sh: manifest_dir_check.sh passes the manifest dir under #[cfg(test)] and in test files, and
# fails on it in other code (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo manifest_dir_check.sh
mkdir -p crates/a/src crates/a/tests
m='std::path::Path::new(env!("CARGO_MANIFEST_DIR"))'
printf '#[cfg(test)]\npub fn crate_dir() -> &'"'"'static std::path::Path {\n    %s\n}\n' "$m" > crates/a/src/lib.rs
printf 'fn f() { let _ = %s; }\n' "$m" > crates/a/tests/golden.rs
git add -A && git commit -qm x
want "under #[cfg(test)] and in a test file pass" 0 'ok'
printf 'pub fn data() -> std::path::PathBuf {\n    %s.join("data")\n}\n' "$m" > crates/a/src/data.rs; git add -A
want "a reader outside test code fails" 1 'crates/a/src/data.rs:2'
printf '#[cfg(test)]\nmod t {}\n\n\n\nfn g() { let _ = %s; }\n' "$m" > crates/a/src/data.rs; git add -A
want "a #[cfg(test)] far above does not cover it" 1 'crates/a/src/data.rs:6'
printf '#[cfg(test)]\nmod t {}\n\n\n%s\n' "fn g() { let _ = $m; }" > crates/a/src/data.rs; git add -A
want "a #[cfg(test)] three lines above covers it, four do not" 1 'crates/a/src/data.rs:5'
printf '#[cfg(test)]\n' > crates/a/src/data.rs; printf 'fn h() { let _ = %s; }\n' "$m" > crates/a/src/next.rs
git add -A
want "a #[cfg(test)] at the end of one file does not cover the next" 1 'crates/a/src/next.rs:1'
printf 'fn h() {}\n' > crates/a/src/next.rs
printf 'fn z() {}\nfn y() { let _ = %s; }\n' "$m" > crates/a/src/zlast.rs; git add -A; rm crates/a/src/next.rs
want "a tracked file gone from the worktree does not hide a later file" 1 'crates/a/src/zlast.rs:2'
finish
