#!/bin/bash
# l1: the typed family's pinned test (gate/tests/typed_family.rs), 2000 draws through the compiler and the gate.
# Usage: l_family.sh <tree> [record]   (record: write the golden with UPDATE_GOLDEN=1)
set -u
cd "$1" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
[ "${2:-}" = record ] && export UPDATE_GOLDEN=1
fail=0
cargo test -p tatic -j 6 --lib -- --ignored --nocapture the_typed_family_is_answered_as_pinned 2>&1 || fail=1
echo "typed family ${2:-check}, fail=$fail" > "${RUN_DIR:?}/headline.txt"
exit $fail
