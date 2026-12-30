#!/usr/bin/env bash
# script_header_check_check.sh: script_header_check.sh passes scripts with a header and fails on one without (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo script_header_check.sh
mkdir -p docs/runs/2026-01-01/scripts
d=docs/runs/2026-01-01/scripts
printf '#!/bin/bash\n# a.sh: does a thing\nx\n' > $d/a.sh; printf '"""b.py: does b"""\nx\n' > $d/b.py; printf 'x\n' > $d/data.txt
git add -A && git commit -qm x
want "a comment and a docstring pass, data files are not scripts" 0 'ok'
printf '#!/bin/bash\nx\n' > $d/c.sh; git add -A; want "a shebang alone is no header" 1 'c.sh'
rm $d/c.sh; : > $d/e.sh; git add -A; want "an empty file is no header" 1 'e.sh'
rm $d/e.sh; printf 'x\n\n\n# d.sh: on line 4\n' > $d/d.sh; git add -A; want "a header on line 4 passes" 0 'ok'
printf 'x\n\n\n\n# d.sh: on line 5\n' > $d/d.sh; git add -A; want "a header on line 5 is too late" 1 'd.sh'
rm $d/d.sh; printf 'x\n' > $d/a0.sh; printf 'x\n' > $d/zz.sh; git add -A; rm $d/a0.sh
want "a tracked file gone from the worktree does not hide a later file" 1 'zz.sh'
finish
