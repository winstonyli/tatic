#!/usr/bin/env bash
# size_check_check.sh: size_check.sh passes a tidy tree and fails on a file over the limit (a throwaway git repo in a temp dir).
. "$(dirname "$0")/lib.sh"; repo size_check.sh
seq 1 1000 > edge.rs; seq 1 10 > small.rs; seq 1 1500 > big.txt
git add -A && git commit -qm x
want "a tidy tree passes" 0 'ok'
seq 1 1001 > edge.rs; git add -A; want "a file over the limit fails" 1 'over 1000: edge.rs (1001 lines)'
seq 1 1000 > edge.rs; seq 1 1200 > new.rs; want "an untracked file is not read" 0 'ok'
git add -A; want "once tracked it fails" 1 'over 1000: new.rs'
finish
