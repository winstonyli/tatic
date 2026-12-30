#!/usr/bin/env bash
# all.sh [--tests] [root]: run every guard `scripts/check/*_check.sh` of <root> (default: this repo), each as its own
# command, and fail if one fails or has no `*_check_check.sh` test beside it. With --tests, run every
# `*_check_check.sh` instead (the guards' own tests, about 3.5 minutes). Exit 1 naming the failures.
tests=0; [ "$1" = --tests ] && { tests=1; shift; }
cd "${1:-$(dirname "$0")/../..}/scripts/check" || exit 2
fail=""
for g in *_check.sh; do
  case $g in *_check_check.sh) continue ;; esac
  [ -f "${g%.sh}_check.sh" ] || { echo "all: $g has no ${g%.sh}_check.sh test"; fail="$fail $g(no test)"; }
  [ $tests = 1 ] || out=$(bash "$g" 2>&1) || { echo "$out" | tail -20; fail="$fail $g"; }
done
if [ $tests = 1 ]; then for t in *_check_check.sh; do out=$(bash "$t" 2>&1) || { echo "$out" | tail -20; fail="$fail $t"; }; done; fi
[ -z "$fail" ] && { echo "all: ok"; exit 0; }
echo "all: failed:$fail"; exit 1
