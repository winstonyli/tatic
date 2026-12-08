#!/bin/bash
# n1 (2026-12-08): the staged table under one declared list (L1_PREC=stage: the precedence is the stage order), with the
# stage lists ltfirst (four stages), each (a stage per operator) and three (lt in the arithmetic stage), from an exe built with
# docs/superpowers/spikes/2026-12-08-staged-table-one-list.patch. Usage, under run.ps1: stage_variants.sh <exe> <law file>;
# prints the spike's L1 and O2 lines per variant, then the fingerprint under the other enumeration orders.
exe=$1; laws=$2
for st in ltfirst each three; do
  for o in base swap rev flip; do
    L1_TABLE=staged L1_PREC=stage L1_STAGES=$st L1_ORDER=$o MACHINE_STATE=0 CHECK_FAST=1 CHECK_LAWFILE="$laws" "$exe" rule-set-kernel-check < /dev/null 2>&1 |
      if [ $o = base ]; then grep '^L1 \|^O2 \|panicked'; else grep '^L1 table\|panicked'; fi
  done
done
