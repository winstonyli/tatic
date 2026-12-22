#!/bin/bash
# t5m_run.sh: run the t5m probe (crates/tatic/tests/t5m.rs, temporary) on term 4 of terms.txt at each d in "$@", wasm direct then JitEngine::apply.
# Env: E = t5m exe, S = scratch dir holding terms.txt. Output lines Q5R.
export Q5_FILE="$S/terms.txt" Q5_TERM=4
for d in "$@"; do
  for w in wasm jit; do
    echo "start $w $d $(date +%T)"
    Q5_WHICH=$w Q5_D=$d "$E" --ignored --nocapture t5m 2>&1 | grep -E "^Q5R|panick|error" 
    echo "end $(date +%T)"
  done
done
