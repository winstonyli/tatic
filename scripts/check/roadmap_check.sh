#!/bin/bash
# roadmap_check.sh [root]: ROADMAP.md names a current milestone. The check itself is the user's global one
# (~/.claude/checks/roadmap_check.sh, beside the rule it enforces in ~/.claude/VERSIONING.md); this guard only runs it
# on this repo, and fails when it is absent. CLAUDE_CHECKS overrides its directory (for the test).
g="${CLAUDE_CHECKS:-$HOME/.claude/checks}/roadmap_check.sh"
[ -f "$g" ] || { echo "roadmap_check: $g is missing"; exit 1; }
bash "$g" "${1:-$(dirname "$0")/../..}"
