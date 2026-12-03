#!/usr/bin/env bash
# catch_unwind_check_check.sh: catch_unwind_check.sh passes listed files and test code, fails on an unlisted file, on a listed file with no catch_unwind and on panic = "abort" (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo catch_unwind_check.sh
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
finish
