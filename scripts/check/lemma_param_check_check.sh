#!/usr/bin/env bash
# lemma_param_check_check.sh: lemma_param_check.sh passes table use, File::open and other crates, and fails on each scope call in church-bv (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo lemma_param_check.sh
mkdir -p crates/church-bv/src/deep crates/tatic/src
f=crates/church-bv/src/deep/x.rs
printf 'let pos = job.lemmas.prove(name, p, s);\nlet f = File::open(path)?;\nlet o = opts.open(&p);\n' > crates/church-bv/src/lib.rs
printf 'let sc = ps.open();\nlet r = ps.bind(ty);\n' > crates/tatic/src/lib.rs
git add -A && git commit -qm x
want "table use, File::open and other crates pass" 0 'ok'
for call in 'let sc = ps.open();' 'let r = ps.bind(s);' 'ps.abandon(sc);' 'ps.close(sc, Binder::Lam, b)' 'ps.check_open(e, ty)' 'use tatic_kernel::Scope;'; do
  printf '%s\n' "$call" > $f; git add -A; want "$call fails" 1 "x.rs:1:"
done
printf 'let sc = ps.open();\n' > $f; git add -A; git rm -q --cached $f; want "an untracked file is not read" 0 'ok'
finish
