#!/bin/bash
# gate.sh <exe A> <exe B> <salts...>: the untimed gate (docs/tier-cycle/, "Under load too"), JOBS=3 with the arm cache.
# Launch it through run.ps1 with -MaxMemGB 18: at JOBS=3 it peaks at 14.8 GB of commit (2026-11-24, serving at
# JOIN_VISIT 20000; docs/tier-cycle/, "Landed: serving and the held-out check join at 20000"), past the default 12,
# and still 14.5 GB with TREE_BITS 16 (2026-12-01-p1-bits16).
# Launched at 14, one gate died at the cap (14.3 GB): a thread that cannot commit its stack reports a stack overflow, so
# read run.json's "memory cap hit" before debugging one (docs/decisions/2026-11-30-a-more-novel-kernel.md, "A leaf budget for the carry cap (j2, 2026-11-30)").
export JOBS=3 ARM_CACHE="$LOCALAPPDATA/claude-runs/tatic/arm-cache"
cd "$(dirname "$0")/../.." && exec scripts/gate/streams_ab.sh "$@"
