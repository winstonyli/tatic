#!/usr/bin/env bash
# catch_unwind_check_check.sh: catch_unwind_check.sh passes listed files, test code and in-file test items (a #[cfg(test)] item, a mod tests block, a #[test] fn under another cfg), fails on an unlisted file, on a listed file with no catch_unwind and on panic = "abort" (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo catch_unwind_check.sh
cp "$here/catch_unwind_sites.pl" scripts/check/
mkdir -p crates/a/src/tests crates/a/src/testing
printf '# note\ncrates/a/src/ok.rs  # why\n' > scripts/check/catch_unwind_allowlist.txt
for f in ok.rs tests.rs x_tests.rs tests/y.rs testing/z.rs; do printf 'std::panic::catch_unwind(f);\n' > crates/a/src/$f; done
printf 'fn plain() {}\n' > crates/a/src/plain.rs
printf '[profile.release]\ndebug = true\n' > Cargo.toml
git add -A && git commit -qm x
want "listed files and test code pass" 0 'ok'
printf 'std::panic::catch_unwind(g);\n' > crates/a/src/plain.rs; git add -A; want "an unlisted file fails" 1 'crates/a/src/plain.rs'
printf 'fn plain() {}\n' > crates/a/src/plain.rs; printf 'fn ok() {}\n' > crates/a/src/ok.rs; git add -A; want "a listed file without one fails" 1 'no longer'
printf 'std::panic::catch_unwind(f);\n' > crates/a/src/ok.rs; printf '[profile.release]\npanic = "abort"\n' > Cargo.toml; git add -A
want "panic = abort fails" 1 'Cargo.toml:2:'
printf '[profile.release]\ndebug = true\n' > Cargo.toml; mkdir -p crates/a/.cargo
printf "[env]\nCARGO_PROFILE_RELEASE_PANIC = 'abort'\n" > crates/a/.cargo/config.toml; git add -A
want "an env-table abort in a nested .cargo fails" 1 'crates/a/.cargo/config.toml:2:'
# in-file test items are skipped (a brace in a string does not end one early); non-test code beside them still fails
printf '[profile.release]\ndebug = true\n' > crates/a/.cargo/config.toml; git add -A
c='std::panic::catch_unwind(f);'
printf '#[cfg(test)]\nfn h() { %s }\n' "$c" > crates/a/src/plain.rs; git add -A; want "a #[cfg(test)] fn is skipped" 0 'ok'
printf 'fn p() {}\n#[cfg(test)]\nmod tests {\n    fn t() { %s }\n}\n' "$c" > crates/a/src/plain.rs; git add -A; want "a mod tests block is skipped" 0 'ok'
printf 'fn p() {}\n#[cfg(windows)]\n#[test]\nfn t() {\n    let s = "}";\n    %s\n}\n' "$c" > crates/a/src/plain.rs; git add -A; want "a #[test] fn under #[cfg(windows)] is skipped" 0 'ok'
printf '#[cfg(test)]\nmod tests {\n    fn t() { %s }\n}\nfn live() { %s }\n' "$c" "$c" > crates/a/src/plain.rs; git add -A; want "a catch_unwind in non-test code beside tests fails" 1 'crates/a/src/plain.rs'
printf 'fn live() { %s }\n#[cfg(test)]\nmod tests {}\n' "$c" > crates/a/src/plain.rs; git add -A; want "code before a test module still counts" 1 'crates/a/src/plain.rs'
printf '#[cfg(test)]\nuse a::b;\nfn live() { %s }\n' "$c" > crates/a/src/plain.rs; git add -A; want "a test item ended by a semicolon does not hide what follows" 1 'crates/a/src/plain.rs'
printf 'mod m {\n    #[cfg(test)]\n    fn t() { %s }\n}\n' "$c" > crates/a/src/plain.rs; git add -A; want "an indented test attribute is not skipped" 1 'crates/a/src/plain.rs'
printf '#[cfg(test)]\nfn t() { %s }\n' "$c" > crates/a/src/plain.rs; printf 'fn ok() {}\n' > crates/a/src/ok.rs; git add -A; want "a listed file whose only catch is in a test item fails" 1 'no longer'
finish
