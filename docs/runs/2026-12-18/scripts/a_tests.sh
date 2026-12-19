#!/bin/bash
# a3: the reading's own tests (gate::reach) under the given prototype arms (TATIC_V_ARM) of the probe tree: each arm's
# failing tests with their left and right values, to stdout. Usage: a_tests.sh <probe tree> <arms...>
tree="$1"; shift
cd "$tree" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
for arm in "$@"; do
  echo "### arm $arm"
  TATIC_V_ARM=$arm cargo test -p tatic --lib -j 6 gate::reach 2>&1 | grep -a -E "^test .*FAILED|^test result|panicked|left:|right:|assertion"
done
echo "reading tests under arms $* done" > "${RUN_DIR}/headline.txt"
