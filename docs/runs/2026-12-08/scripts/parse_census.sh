#!/bin/bash
# o2 (2026-12-08): the representatives `Machine::parse` refuses, per table and sort, from an exe built with
# docs/superpowers/spikes/2026-12-08-staged-table-parse-census.patch. Usage, under run.ps1: parse_census.sh <exe> <law file>;
# prints the spike's L1 and O2 lines for the flat table and the staged one under both stage lists (base, ltfirst).
exe=$1; laws=$2
for a in flat:base staged:base staged:ltfirst; do
  L1_TABLE=${a%%:*} L1_STAGES=${a##*:} MACHINE_STATE=0 CHECK_FAST=1 CHECK_LAWFILE="$laws" "$exe" rule-set-kernel-check < /dev/null 2>&1 | grep '^L1 \|^O2 \|^CHECKED\|panicked'
done
# the lt-first stage list under the other enumeration orders: one fingerprint expected
for o in swap rev flip; do
  L1_TABLE=staged L1_STAGES=ltfirst L1_ORDER=$o MACHINE_STATE=0 CHECK_FAST=1 CHECK_LAWFILE="$laws" "$exe" rule-set-kernel-check < /dev/null 2>&1 | grep '^L1 table\|panicked'
done
