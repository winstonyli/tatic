#!/usr/bin/env bash
# front_matter_check_check.sh: front_matter_check.sh passes each allowed status and fails on none, a bad one or a missing successor (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo front_matter_check.sh
mkdir -p docs/superpowers/specs docs/superpowers/plans
d=docs/superpowers
printf -- '---\nstatus: draft\n---\n# a\n' > $d/specs/a.md; printf -- '---\r\nstatus: done\r\n---\r\n# b\r\n' > $d/plans/b.md
printf -- '---\nstatus: "superseded-by: a.md"\n---\n# c\n' > $d/specs/c.md; printf '# not a spec\n' > $d/README.md
git add -A && git commit -qm x
want "allowed statuses and CRLF pass, other files are not read" 0 'ok'
printf '# d\n' > $d/plans/d.md; git add -A; want "no front matter fails" 1 'd.md: no front matter'
rm $d/plans/d.md; printf -- '---\nstatus: parked\n---\n' > $d/plans/e.md; git add -A; want "a bad status fails" 1 'e.md: bad status: parked'
rm $d/plans/e.md; printf -- '---\ntitle: x\n---\nstatus: done\n' > $d/plans/f.md; git add -A; want "a status below the front matter fails" 1 'f.md: bad status: none'
rm $d/plans/f.md; printf -- '---
---
status: done
' > $d/plans/f.md; git add -A; want "empty front matter does not read the body" 1 'f.md: bad status: none'
rm $d/plans/f.md; printf -- '---
status: done
# no close
' > $d/plans/f.md; git add -A; want "unclosed front matter fails" 1 'f.md: bad status: none'
rm $d/plans/f.md; : > $d/plans/h.md; git add -A; want "an empty file fails" 1 'h.md: no front matter'
rm $d/plans/h.md; printf -- '---\nstatus: "superseded-by: gone.md"\n---\n' > $d/specs/g.md; git add -A; want "a missing successor fails" 1 'g.md: superseded by a missing file'
rm $d/specs/g.md; printf -- '---\nstatus: done\t\n---\n' > $d/plans/t.md; git add -A
want "a trailing tab in the status fails" 1 't.md: bad status: done'
rm $d/plans/t.md; printf -- '---\nstatus: bogus\n---\n' > $d/plans/a0.md; printf -- '---\nstatus: bogus\n---\n' > $d/plans/zz.md
git add -A; rm $d/plans/a0.md
want "a tracked file gone from the worktree does not hide a later file" 1 'zz.md: bad status: bogus'
finish
