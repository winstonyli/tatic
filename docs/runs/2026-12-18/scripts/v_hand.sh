#!/bin/bash
# v2 hand terms and the reading's tests under each prototype arm (TATIC_V_ARM 0 to 4) of the probe-v tree: the zz_v2
# rows and each arm's failing tests, to stdout. Usage: v_hand.sh <probe tree>
cd "$1" || exit 2
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"
for arm in 0 1 2 3 4; do
  echo "### arm $arm"
  TATIC_V_ARM=$arm cargo test -p tatic --lib -j 6 -- --ignored --nocapture zz_v2 2>&1 | grep "^zzv2"
  TATIC_V_ARM=$arm cargo test -p tatic --lib -j 6 gate::reach 2>&1 | grep -E "^test .*FAILED|^test result|panicked|left:|right:|assertion"
done
echo "hand terms done" > "${RUN_DIR}/headline.txt"
