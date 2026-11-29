#!/bin/bash
# y4 (2026-11-29): p2's icount of the l3 gate's W50 mines (salts 4-6, mines 0 and 1, A = cap 100, B = cap 50, m3's N exe) for
# loop 2: check s4's mines 0 and 1 reproduce the saved rules, then count. Usage under run.ps1: loop2count.sh
s="$(dirname "$0")/../../2026-11-28/scripts/icgate.sh"
LOOP=2 bash "$s" check && LOOP=2 bash "$s" count
