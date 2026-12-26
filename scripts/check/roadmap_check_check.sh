#!/usr/bin/env bash
# roadmap_check_check.sh: roadmap_check.sh passes a ROADMAP.md with a milestone, fails on one with none, and fails when the global check is absent (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo roadmap_check.sh
printf '# Roadmap\n\n- v0.3 **Name** - one sentence.\n' > ROADMAP.md; want "a milestone passes" 0 'roadmap_check: ok'
printf '# Roadmap\n\nNo milestone is set.\n' > ROADMAP.md; want "no milestone fails" 1 'names no milestone'
printf '# Roadmap\n\n- v0.3 **Name** - one sentence.\n' > ROADMAP.md
export CLAUDE_CHECKS="$t/nowhere"; want "an absent global check fails" 1 'is missing'; unset CLAUDE_CHECKS
finish
