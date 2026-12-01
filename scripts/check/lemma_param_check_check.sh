#!/usr/bin/env bash
# lemma_param_check_check.sh: lemma_param_check.sh passes table use, File::open and other crates, and fails on each scope call in church-bv (throwaway git repo).
here="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
mkdir -p "$t/scripts/check" "$t/crates/church-bv/src/deep" "$t/crates/tatic/src" && cp "$here/lemma_param_check.sh" "$t/scripts/check/"
cd "$t" && git init -q . && git config user.email a@b && git config user.name t
f=crates/church-bv/src/deep/x.rs
printf 'let pos = job.lemmas.prove(name, p, s);\nlet f = File::open(path)?;\nlet o = opts.open(&p);\n' > crates/church-bv/src/lib.rs
printf 'let sc = ps.open();\nlet r = ps.bind(ty);\n' > crates/tatic/src/lib.rs
git add -A && git commit -qm x
fail=0
want() { # <case> <rc> <grep text>
  out=$(bash scripts/check/lemma_param_check.sh .); rc=$?
  { [ $rc = "$2" ] && echo "$out" | grep -q "$3"; } || { echo "FAIL: $1 (rc=$rc)"; echo "$out"; fail=1; }
}
want "table use, File::open and other crates pass" 0 'ok'
for call in 'let sc = ps.open();' 'let r = ps.bind(s);' 'ps.abandon(sc);' 'ps.close(sc, Binder::Lam, b)' 'ps.check_open(e, ty)' 'use tatic_kernel::Scope;'; do
  printf '%s\n' "$call" > $f; git add -A; want "$call fails" 1 "x.rs:1:"
done
printf 'let sc = ps.open();\n' > $f; git add -A; git rm -q --cached $f; want "an untracked file is not read" 0 'ok'
[ $fail = 0 ] && echo "lemma_param_check_check: ok"
exit $fail
