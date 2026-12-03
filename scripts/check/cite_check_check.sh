#!/usr/bin/env bash
# cite_check_check.sh: cite_check.pl resolves section cites against heading, list and emphasis lines (fixture docs in a temp dir).
. "$(dirname "$0")/lib.sh"; tmp
mkdir -p "$t/docs/tier-cycle"
printf '## A heading\n\n*An italic lead-in (2026-01-01, run x).* body\n- **Bold bullet: with colon (note)** more\n' > "$t/docs/tier-cycle/a.md"
run() { printf '%s\n' "$1" > "$t/PARKED.md"; perl "$here/cite_check.pl" "$t" PARKED.md; }
guard=(run)
want "three forms resolve" 0 '^3 section cites checked, 0 unresolved' 'see `docs/tier-cycle/`, "A heading" and docs/tier-cycle/ section "An italic lead-in" and `docs/tier-cycle/` "Bold bullet: with colon".'
want "a missing section fails and is named" 1 'No such section' 'see `docs/tier-cycle/`, "No such section".'
want "a wrapped title resolves" 0 '' 'see `docs/tier-cycle/`, "An italic
  lead-in (2026-01-01, run x)".'
mkdir -p "$t/docs/related-work"; printf '## 9. x\n' > "$t/docs/related-work/09-x.md"; printf '## 12. y\n' > "$t/docs/related-work/12-y.md"
want "§ cites resolve to numbered files, in both orders" 0 '^3 section cites checked, 0 unresolved' 'see `docs/related-work/` §9 and §12, and §12 of `docs/related-work/`.'
want "a § with no file fails and is named" 1 '§13' 'see `docs/related-work/` §9 and §13.'
want "section N, sec N and bare numbers resolve" 0 '^5 section cites checked, 0 unresolved' 'see `docs/related-work/` section 9, sections 9 and 12, `docs/related-work/` 12 and docs/related-work/ sec 9.'
want "a section N with no file fails" 1 '§13' 'see `docs/related-work/` section 13.'
want "a curly-quoted title is read" 1 'No such section' 'see `docs/tier-cycle/`, “No such section”.'
long=$(printf 'x%.0s' {1..120}); printf '## %s\n' "$long" >> "$t/docs/tier-cycle/a.md"
want "a long title is read" 0 '^1 section cites checked' "see docs/tier-cycle/, \"$long\"."
mkdir -p "$t/crates"; rs() { printf '%s\n' "$1" > "$t/crates/x.rs"; perl "$here/cite_check.pl" "$t" crates/x.rs; }
guard=(rs)
want "a cite wrapped in a code comment resolves" 0 '^2 section cites checked, 0 unresolved' '/// see `docs/related-work/`
/// section 9, and `docs/tier-cycle/`,
/// "A heading".'
want "a code cite with no section fails" 1 'no section' "// see docs/related-work/'s own discussion."
want "a code string is not a cite, a parenthesised title is" 0 '^1 section cites checked, 0 unresolved' 'let p = "docs/tier-cycle/"; // see `docs/tier-cycle/` ("A heading").'
guard=(run)
want "a doc naming a directory with no section fails" 1 'no section' 'findings are in `docs/related-work/`.'
want "the index and a TOUR cite pass" 0 '' 'the index is `docs/related-work/README.md`, a TOUR cite `docs/tier-cycle/#A heading`.'
cm() { printf '%s\n' "$2" > "$t/$1"; perl "$here/cite_check.pl" "$t" "$1"; }
guard=(cm x.sh)
want "a shell comment is read" 1 'No such section' '# see docs/tier-cycle/, "No such section".'
guard=(cm x.toml)
want "a toml comment is read, its strings are not" 0 '^1 section cites checked, 0 unresolved' '# see docs/tier-cycle/, "A heading".
p = "docs/tier-cycle/"'
guard=(cm x.sh)
want "a long doc's old name fails" 1 'old name' '# see docs/tier-cycle.md, "A heading".'
guard=(run)
want "a title cut mid-word fails" 1 '' 'see `docs/tier-cycle/`, "A hea".'
out=$(run 'see `docs/tier-cycle/`, "A heading and a stray quote
then docs/tier-cycle/ bare, and much later on '"$long$long"' a "tail'); rc=$?
{ [ $rc = 1 ] && [ "$(echo "$out" | grep -c 'no section')" = 2 ]; } || fails "an unclosed quote does not swallow what follows" $rc "$out"
mkdir -p "$t/docs/decisions"; printf '# D\n\n## Finding\n\nbody "Mid line"\n### Rules that hold (x1, 2026-11-30)\n- **Bold lead-in: more** text\n- **`Coded`**: a code-marked lead-in\n' > "$t/docs/decisions/d.md"
want "a section cite to one doc resolves against its headings and lead-ins" 0 '^4 section cites checked, 0 unresolved' 'see `docs/decisions/d.md`, "Finding" and docs/decisions/d.md, section "Rules that hold (x1, 2026-11-30)" and docs/decisions/d.md, "Bold lead-in" and docs/decisions/d.md, "Coded".'
want "a one-doc title must start a line" 1 'Mid line' 'see `docs/decisions/d.md`, "Mid line".'
want "a cite to a missing doc fails" 1 'gone.md' 'see `docs/decisions/gone.md`, "Finding".'
out=$(run 'see `docs/decisions/d.md`,
  "Finding",
  "Rules that hold (x1, 2026-11-30)" and
  "No such rule", verified.'); rc=$?
{ [ $rc = 1 ] && echo "$out" | grep -q '^3 section cites checked, 1 unresolved' && echo "$out" | grep -q 'No such rule'; } || fails "every title of a listed cite is checked" $rc "$out"
want "a listed cite to a long doc checks every title" 1 'No such section' 'see `docs/tier-cycle/`, "A heading" and "No such section".'
rm -f "$t"/x.sh "$t"/x.toml "$t"/crates/x.rs; rm -rf "$t/docs/decisions"; mkdir -p "$t/docs/runs" "$t/docs/superpowers" "$t/scripts/check"
for f in docs/runs/r.md docs/runs.md docs/superpowers/s.md scripts/check/c.sh; do printf '# in docs/tier-cycle/ somewhere\n' > "$t/$f"; done
printf 'in `docs/tier-cycle/`, "A heading".\n' > "$t/PARKED.md"; printf 'in docs/tier-cycle/ alone\n' > "$t/new.md"
git -C "$t" init -q . && git -C "$t" add -A 2>/dev/null
out=$(perl "$here/cite_check.pl" "$t" 2>&1); rc=$?
{ [ $rc = 1 ] && echo "$out" | grep -q '^new.md: docs/tier-cycle/ with no section' && [ "$(echo "$out" | grep -c 'no section')" = 1 ]; } || fails "by default every tracked doc is read but the history and the guards" $rc "$out"
finish
