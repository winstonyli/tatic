#!/usr/bin/env bash
# tp2_tables.sh (2026-12-06, w3: the class table's lock re-profiled on main after TP1): the lock's shares in one cold sweep at salt 1
# (run 2026-12-06-w3-tp2-prof, built and profiled by docs/runs/2026-12-03/scripts/tp_build.sh and tp_prof.sh, flattened by tp_flat.py).
# Usage: bash docs/runs/2026-12-06/scripts/tp2_tables.sh > docs/runs/2026-12-06/tp2-profile.txt
R="$(cygpath -w "$LOCALAPPDATA/claude-runs/tatic/2026-12-06-w3-tp2-prof/C")"
Q() { python -P docs/runs/2026-12-03/scripts/tp_query.py "$R" "$@" < /dev/null; }
echo "== run 2026-12-06-w3-tp2-prof, commit 10eeb5f0, one cold sweep, cpu 99% at the start: profile shares only (no timing claim)"; Q stage
echo; echo "== inclusive shares"
Q incl 'Mutex::lock' 'lock_contended' 'Mutex::unlock' 'Classes::lookup' 'Classes::rep' 'Classes::normalize' 'ValueMemo::fill' 'stream_laws' 'SharedMemo::lock' 'mi_'
echo; echo "== nearest own-crate frame outside Mutex::lock"; Q up 'Mutex::lock' 12
echo; echo "== leaf shares under Classes::lookup"; Q self 'Classes::lookup' 12
echo; echo "== leaf shares under Classes::rep"; Q self 'Classes::rep' 8
echo; echo "== utilisation (30 s bins)"; Q util 30
