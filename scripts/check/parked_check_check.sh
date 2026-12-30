#!/usr/bin/env bash
# parked_check_check.sh: parked_check.sh passes an entry whose last `Status:` has a word of the set (a compound one
# too, CRLF too, a word on a later line too) and fails on an entry with no `Status:` label, on a status outside the set,
# on one whose only matching word is in an earlier `Status:` (the last one decides), and on one whose entry ends at a
# blank line or heading, with the word "parked" in the prose after it (scratch PARKED.md files, one per case).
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
want "a word only in an earlier Status fails" 1 'Two.*none of the set'
printf -- '- **Two** - what: y. Status: done.\n  Evidence: x.\n  Status: decided against.\n' > PARKED.md
want "the last Status decides: a word in it passes" 0 'ok'
printf -- '- **Two** - what: y.\n  Status: done\n  and then decided against.\n' > PARKED.md
want "a word on a later line of the last clause passes" 0 'ok'
printf -- '- **Two** - what: y.\n  Status: done.\n\n## B\n\nNotes: parked, held for later.\n' > PARKED.md
want "prose after a blank line and a heading is not the entry's status" 1 'Two.*none of the set'
printf -- '- **Two** - what: y.\n  Status: done.\n## B\nNotes: this is parked.\n' > PARKED.md
want "prose after a heading with no blank line is not the entry's status" 1 'Two.*none of the set'
printf -- '- **Two** - what: y.\n  Status: done.\n\nNotes: this is parked.\n' > PARKED.md
want "prose after a blank line alone is not the entry's status" 1 'Two.*none of the set'
printf -- '- **Two** - what: y.\n  Status: done\n  and then decided against.\n' > PARKED.md
printf -- '## B\n- **Three** - what: z.\n' >> PARKED.md
out=$(bash scripts/check/parked_check.sh . 2>&1); rc=$?
{ [ $rc = 1 ] && echo "$out" | grep -q '^- \*\*Three' && ! echo "$out" | grep -q '^- \*\*Two'; } ||
  fails "the next entry is checked, and only it is reported" $rc "$out"
finish
