#!/bin/bash
# f1 tax answer check: proof-cost-split on m2's inputs and on held_13 (ltf gate salt-1 loop-3 rules) at TAXMODE 0-3 (5: instantiation ticks and time, g2); COST lines and work must match across modes. Usage: ctax_answers.sh [workloads] [modes] (default "m2 held13" "0 1 2 3")
exe="$LOCALAPPDATA/cargo-targets/tatic-ctax/release/church-bv.exe"
in="$(cygpath -m "/c/Users/Winston Li/Documents/GitHub/tatic/docs/runs/2026-11-07/m2-inputs")"
R="$(cygpath -m "$LOCALAPPDATA/claude-runs/tatic/2026-11-22-ltf-gate/s1_A/cold_streams_streams_3_none/rules.txt")"
H="$(cygpath -m "/c/Users/Winston Li/Documents/GitHub/tatic/crates/church-bv/data/held_13.txt")"
for m in ${2:-0 1 2 3}; do
  case " ${1:-m2 held13} " in *" m2 "*) TAXMODE=$m CHECK_FAMILY=cmp3d CHECK_RULES="$in/rules.txt" CHECK_LAWFILE="$in/laws_serve_100.txt" "$exe" proof-cost-split < /dev/null 2>&1 | grep -E "^(COST|tax|inst)|panic" | sed "s/ build=[0-9.]*ms check=[0-9.]*ms//; s/^/m2 $m /"

  ;; esac
  case " ${1:-m2 held13} " in *" held13 "*) TAXMODE=$m CHECK_RULES="$R" CHECK_LAWFILE="$H" "$exe" proof-cost-split < /dev/null 2>&1 | grep -E "^(COST|tax|inst)|panic" | sed "s/ build=[0-9.]*ms check=[0-9.]*ms//; s/^/held13 $m /"

  ;; esac
done
