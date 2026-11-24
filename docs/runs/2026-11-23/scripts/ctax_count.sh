#!/bin/bash
# f1 tax counts: retired instructions of proof-cost-split per TAXMODE, one exe copy per mode with its own .env (the Samply task passes no env); arms rotated across batches (ICOUNT.md). Usage: [TAG=b2] ctax_count.sh m2|held13 <runs per call> <batches> [modes]
set -u
w=$1; n=$2; b=$3; modes=${4:-"0 1 2 3"}
src="$LOCALAPPDATA/cargo-targets/tatic-ctax/release/church-bv.exe"
base="$LOCALAPPDATA/cargo-targets/tatic-ctax/modes-${TAG:-b1}"   # TAG names the build, so copies of two builds never mix
in="$(cygpath -w "/c/Users/Winston Li/Documents/GitHub/tatic/docs/runs/2026-11-07/m2-inputs")"
R="$(cygpath -w "$LOCALAPPDATA/claude-runs/tatic/2026-11-22-ltf-gate/s1_A/cold_streams_streams_3_none/rules.txt")"
H="$(cygpath -w "/c/Users/Winston Li/Documents/GitHub/tatic/crates/church-bv/data/held_13.txt")"
for m in $modes; do
  d="$base/$w-$m"; mkdir -p "$d"; cp -f "$src" "$d/church-bv.exe"
  if [ "$w" = m2 ]; then printf 'TAXMODE=%s\nCHECK_FAMILY=cmp3d\nCHECK_RULES=%s\nCHECK_LAWFILE=%s\n' $m "$in\\rules.txt" "$in\\laws_serve_100.txt" > "$d/church-bv.exe.env"
  else printf 'TAXMODE=%s\nCHECK_RULES=%s\nCHECK_LAWFILE=%s\n' $m "$R" "$H" > "$d/church-bv.exe.env"; fi
done
for k in $(seq 1 $b); do
  set -- $modes; for i in $(seq 2 $k); do x=$1; shift; set -- "$@" $x; done   # rotate the arm order each batch
  for m in "$@"; do
    out=$(powershell -NoProfile -File "$USERPROFILE/.claude/samply/icount.ps1" -Exe "$(cygpath -w "$base/$w-$m/church-bv.exe")" -Runs $n -Cpu 4 -ExeArgs proof-cost-split 2>&1) || { echo "icount failed: $w mode $m batch $k" >&2; echo "$out" >&2; exit 1; }
    echo "$out" | awk -v w=$w -v m=$m -v k=$k '$1 ~ /^[0-9]+$/ && NF==3 {print w, "mode", m, "batch", k, $3} /best/ {print w, "mode", m, "batch", k, "summary:", $0}'
  done
done
