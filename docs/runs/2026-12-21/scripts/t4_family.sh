#!/bin/bash
# t4 osfam: does the one-source spike keep every verdict of the pinned typed family? Commands as run (2026-12-21).
# Temporary test edit (not kept): in typed_family.rs the line `*counts.entry(outcome(&src)).or_default() += 1;` became
# `let o = outcome(&src); if let Some(p)=env FAMILY_DUMP {append "<n>\t<o>\t<src>" to p}; *counts.entry(o)...`.
git checkout --detach 57e207c1
export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-osfam"
T=the_typed_family_is_answered_as_pinned
# control (unpatched, dump edit only): run 2026-12-21-osfam-control, passed, 117.6 s test time (+12 min cold build)
FAMILY_DUMP=dump_control.tsv powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name osfam-control -Affinity CFF -Detach -Command "cargo test -p tatic --lib -j 6 $T -- --ignored --nocapture"
git apply docs/runs/2026-12-21/patches/one_source.patch
# spike: run 2026-12-21-osfam-spike, passed, 60.5 s test time
FAMILY_DUMP=dump_spike.tsv powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind probe -Name osfam-spike -Affinity CFF -Detach -Command "cargo test -p tatic --lib -j 6 $T -- --ignored --nocapture"
cmp dump_control.tsv dump_spike.tsv && echo identical
