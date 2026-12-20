#!/bin/bash
# k1 control: the spike's terms with the own word mis-built (SPIKE_MUT 1, 2) and as built (0), first 12 terms each.
# Calls the spike tree copy of k_spike_run.sh (spike_k_run.sh there).
export SPIKE_N=12
for m in 1 2 0; do export SPIKE_MUT=$m SPIKE_TAG=ctl$m; echo "### mut $m"; bash "C:/Users/WINSTO~1/Documents/GitHub/tatic/.claude/worktrees/spike-k/spike_k_run.sh" | grep -a "SPIKE\|test result\|panicked" | cut -c1-140; done
