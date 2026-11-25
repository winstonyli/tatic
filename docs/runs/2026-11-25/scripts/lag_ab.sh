#!/bin/bash
# T2 of the lagged-machine plan (2026-11-25): main against the lag branch (Pair::parse, shr1 as a one-step lag).
# (a) the held-out check with no mined rules (CHECK_FAST=1) on every crates/church-bv/data/held_<band>.txt, arms main,
#     lag and lag with ABLATE=shrmask: per band, missed (proved minus free, plus not proved: M) and not proved, from the
#     CHECKED line; (b) band 11 with CHECK_FAST=0 on lag, every proof kernel-checked; (c) scripts/gate/streams_ab.sh main
#     against lag at salts 1 2 3 (JOBS=2, ARM_MB=20480).
# Usage: lag_ab.sh <main exe> <lag exe> (copied into $RUN_DIR/exes first; lag_build.sh builds them)
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
mkdir -p "$RUN_DIR/exes" "$RUN_DIR/held"
cp "$1" "$RUN_DIR/exes/main.exe" && cp "$2" "$RUN_DIR/exes/lag.exe" || exit 1
main="$RUN_DIR/exes/main.exe"; lag="$RUN_DIR/exes/lag.exe"
: > "$RUN_DIR/held/none.txt"; none=$(cygpath -w "$RUN_DIR/held/none.txt")
check() { # <exe> <law file> <out> [env...]: one rule-set-kernel-check, its output to <out>
  local exe=$1 laws=$2 out=$3; shift 3
  env MACHINE_STATE=0 CHECK_RULES="$none" CHECK_LAWFILE="$(cygpath -w "$laws")" "$@" "$exe" rule-set-kernel-check < /dev/null > "$out" 2>&1
}
counts() { # <out>: `missed <M> notproved <n>` from its CHECKED line
  local line p f n
  line=$(grep '^CHECKED ' "$1") || { echo "no CHECKED line"; return 1; }
  p=$(sed -E 's/^CHECKED ([0-9]+) .*/\1/' <<< "$line"); f=$(sed -E 's/.*\(([0-9]+) with.*/\1/' <<< "$line"); n=$(sed -E 's/.*\), ([0-9]+) not proved.*/\1/' <<< "$line")
  echo "missed $((p - f + n)) notproved $n"
}
echo "== (a) held-out, no mined rules, CHECK_FAST=1"
for band in 11 13 15 17; do
  hf="$root/crates/church-bv/data/held_$band.txt"
  for arm in main lag lag_shrmask; do
    exe=$lag; ev=(CHECK_FAST=1); [ $arm = main ] && exe=$main; [ $arm = lag_shrmask ] && ev+=(ABLATE=shrmask)
    out="$RUN_DIR/held/${arm}_$band.txt"; check "$exe" "$hf" "$out" "${ev[@]}" &
  done
  wait
  for arm in main lag lag_shrmask; do echo "band $band $arm: $(counts "$RUN_DIR/held/${arm}_$band.txt")"; done
done
echo "== (b) band 11 on lag, CHECK_FAST=0"
check "$lag" "$root/crates/church-bv/data/held_11.txt" "$RUN_DIR/held/lag_11_kernel.txt" CHECK_FAST=0; rc=$?
echo "band 11 lag kernel: exit $rc, $(grep '^CHECKED ' "$RUN_DIR/held/lag_11_kernel.txt" || echo 'no CHECKED line')"
echo "== (c) streams_ab.sh main lag 1 2 3"
JOBS=2 ARM_MB=20480 bash "$root/scripts/gate/streams_ab.sh" "$main" "$lag" 1 2 3 > "$RUN_DIR/streams_ab.log" 2>&1; rc_c=$?
tail -n 40 "$RUN_DIR/streams_ab.log"
echo "lag_ab: (b) exit $rc, (c) exit $rc_c" | tee "$RUN_DIR/headline.txt"
[ $rc = 0 ] && [ $rc_c = 0 ]
