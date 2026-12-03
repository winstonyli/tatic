#!/usr/bin/env bash
# path_cite_check_check.sh: path_cite_check.pl fails on a backticked repo path that does not exist, unless a gone-word marks it (fixtures in a temp dir).
. "$(dirname "$0")/lib.sh"; tmp
mkdir -p "$t/crates/a/src" "$t/scripts/study" && : > "$t/crates/a/src/lib.rs" && : > "$t/scripts/study/x.sh"
run() { printf '%s\n' "$1" > "$t/NOTES.md"; perl "$here/path_cite_check.pl" "$t" NOTES.md; }
guard=(run)
want "existing paths with suffixes pass" 0 '^4 path cites checked, 0 broken' 'see `crates/a/src/lib.rs#parse`, `crates/a/src/lib.rs:12`, `crates/a/src/` and `scripts/study/x.sh`.'
want "a missing path fails and is named" 1 'scripts/gone.sh' 'see `scripts/gone.sh`.'
want "a path marked deleted is skipped" 0 '^0 path cites checked' 'see `scripts/gone.sh` (deleted in abc1234).'
want "a gone-word on the line before counts" 0 '' 'it was removed:
`scripts/gone.sh` held the loop.'
want "globs and placeholders are skipped" 0 '^0 path cites checked' 'globs `scripts/*.sh`, templates `docs/runs/<date>/` and `crates/{a,b}` name no file.'
want "trailing punctuation inside the backticks is dropped" 0 '' 'a sentence ending in `crates/a/src/lib.rs`, and `crates/a/src/lib.rs`.'
want "an unquoted path is not a cite" 0 '' 'plain scripts/gone.sh outside backticks is prose.'
mkdir -p "$t/docs/runs" "$t/docs/superpowers" "$t/scripts/check"
for f in docs/runs/r.md docs/runs.md docs/superpowers/s.md scripts/check/c.sh; do printf 'see `scripts/gone.sh`\n' > "$t/$f"; done
printf 'see `scripts/study/x.sh`\n' > "$t/NOTES.md"
git -C "$t" init -q . && git -C "$t" add -A 2>/dev/null
guard=(perl "$here/path_cite_check.pl" "$t")
want "the history and the guards are not scanned" 0 '^1 path cites checked, 0 broken'
printf 'see `scripts/gone.sh`\n' > "$t/new.md"; git -C "$t" add new.md
want "a tracked doc is scanned by default" 1 'new.md'
rm "$t/new.md" && git -C "$t" rm -q --cached new.md
mkdir -p "$t/scripts/local" && : > "$t/scripts/local/y.sh" && printf 'scripts/local/\n' > "$t/.gitignore"
printf 'see `scripts/local/y.sh` and `scripts/local/`\n' > "$t/NOTES.md"
want "a gitignored path counts as missing (it exists on one machine only)" 1 '2 broken'
guard=(run)
want "a build output under target/ is skipped" 0 '^0 path cites checked' 'run `tools/x/target/release/x.exe` after the build.'
finish
