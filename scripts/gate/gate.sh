#!/bin/bash
# gate.sh <exe A> <exe B> <salts...>: the untimed gate (docs/tier-cycle/, "Under load too"), JOBS=3 with the arm cache.
# Launch it through run.ps1 with -MaxMemGB 15: at JOBS=3 it peaks at 14.8 GB of commit (2026-11-24, serving at
# JOIN_VISIT 20000; docs/tier-cycle/, "Landed: serving and the held-out check join at 20000"), past the default 12.
export JOBS=3 ARM_CACHE="$LOCALAPPDATA/claude-runs/tatic/arm-cache"
cd "$(dirname "$0")/../.." && exec scripts/gate/streams_ab.sh "$@"
