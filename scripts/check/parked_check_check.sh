#!/usr/bin/env bash
# parked_check_check.sh: parked_check.sh passes an entry whose last `Status:` has a word of the set (a compound one
# too, CRLF too) and fails on an entry with no `Status:` label, on a status outside the set, and on one whose only
# matching word is in an earlier clause (scratch PARKED.md files).
. "$(dirname "$0")/lib.sh"; repo parked_check.sh
printf '# Parked work\n\n## A\n\n- **One** - what: x.\n  Status: parked.\n' > PARKED.md
printf -- '- **Two** - what: y. Status: held for a run.\n' >> PARKED.md
want "a status with a word of the set passes" 0 'ok'
printf -- '- **Two** - what: y.\n  Status: (a) parked; (b) decided against.\r\n' > PARKED.md
want "a compound status and a CRLF pass" 0 'ok'
printf -- '- **Two** - what: y. Trigger: none. Parked.\n- **Three** - what: z.\n  Status: parked.\n' > PARKED.md
want "an entry with no Status label fails" 1 'Two.*no `Status:` label'
printf -- '- **Two** - what: y.\n  Status: P1 landed.\n' > PARKED.md
want "a status outside the set fails" 1 'Two.*none of the set'
printf -- '- **Two** - what: y. Status: parked.\n  Evidence: x.\n  Status: done.\n' > PARKED.md
want "a word only in an earlier Status clause fails" 1 'Two.*none of the set'
printf -- '- **Two** - what: y.\n  Status: done\n  and then decided against.\n' > PARKED.md
printf -- '## B\n- **Three** - what: z.\n' >> PARKED.md
want "a word on a later line of the last clause passes; the next entry is checked" 1 '^- \*\*Three'
finish
