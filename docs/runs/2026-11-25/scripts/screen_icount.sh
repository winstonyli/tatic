#!/bin/bash
# h2 (2026-11-25): one salt-1 sweep (2 lanes) of the exe built from docs/runs/2026-11-25/patches/h2-pair-screen.patch on 7703a5d
# (cargo-targets/tatic-screen), counted pinned to CPU 4 (ICOUNT.md); compare with run 2026-11-25-lag-icount's lag runs.
e="$RUN_DIR/exe"; mkdir -p "$e"; cp "$LOCALAPPDATA/cargo-targets/tatic-screen/sweep/church-bv.exe" "$e/" || exit 1
printf '%s\n' MACHINE_STATE=0 SALT=1 "SWEEP_OUT=$(cygpath -w "$RUN_DIR/out")" > "$e/church-bv.exe.env"
powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$e/church-bv.exe")" -Runs 1 -Cpu 4 -ExeArgs sweep -Out "$(cygpath -w "$RUN_DIR/icount")" < /dev/null > "$RUN_DIR/count.txt" 2>&1
awk -F'\t' '$1 ~ /^[0-9]+$/ { s += $3; n++ } END { printf "screen: %d procs %.0f\n", n, s }' "$RUN_DIR/count.txt" | tee "$RUN_DIR/headline.txt"
