#!/usr/bin/env bash
# layout_check_check.sh: layout_check.sh passes files in their places and fails on a script under scripts/ outside check/ and gate/, a stray .patch or a second sweep recipe (throwaway git repo).
. "$(dirname "$0")/lib.sh"; repo layout_check.sh
mkdir -p scripts/gate docs/runs/2026-01-01/patches docs/superpowers/spikes; touch scripts/gate/a.sh docs/runs/2026-01-01/patches/a.patch docs/superpowers/spikes/b.patch
git add -A && git commit -qm x
want "role directories pass" 0 'ok'
touch scripts/loose.sh; git add -A; want "a file directly in scripts/ fails" 1 'loose.sh'
rm scripts/loose.sh; mkdir scripts/study; touch scripts/study/one.sh; git add -A; want "a third role directory fails" 1 'study/one.sh'
rm -r scripts/study; touch docs/superpowers/specs.patch; git add -A; want "a patch outside its folders fails" 1 "specs.patch"
rm docs/superpowers/specs.patch; printf 'SWEEP_%s=x\n' OUT | tee scripts/gate/arm_env.sh > docs/record.sh; git add -A; want "the recipe in its home passes, a record is not read" 0 'ok'
cp scripts/gate/arm_env.sh scripts/gate/copy.sh; git add -A; want "a second sweep recipe fails" 1 'copy.sh'
finish
