#!/bin/bash
# p1 (2026-11-28): A/A of icount across 6 CPUs: m3's N exe (cap 50) on w1's mine 0, 3 runs on CPUs 0-5, against m3's
# one-CPU counts (1511.7-1512.0 G); a spread near m3's 0.02% lets p2 count the gate's loop-1 mines this way.
CPUS=0,1,2,3,4,5 RUNS=3 bash "$(dirname "$0")/icmine.sh" count N
