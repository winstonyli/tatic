# ipc_tally.awk: from `xperf -a dumper` of a pmcprof trace (stdin), the PmcInterrupt samples of the church-bv.exe process
# with the most of them, per leaf function: first line `pid <pid> instr <n> cycles <n> ipc <x>` (sample counts, each one
# 4e6 events), then `<instr>\t<cycles>\t<function>` rows, most instructions first. A function name may hold commas: it is
# every field between the CPU (6th) and the profile source (second last).
BEGIN { FS = "," }
$1 ~ /^ *PmcInterrupt$/ && $3 ~ /church-bv\.exe/ {
  n = split($0, f, ",")
  src = f[n - 1]; gsub(/ /, "", src)
  fn = f[7]; for (i = 8; i <= n - 2; i++) fn = fn "," f[i]
  gsub(/^ +| +$/, "", fn)
  p = $3; sub(/.*\( */, "", p); sub(/ *\).*/, "", p)
  k = p SUBSEP fn
  if (src == "InstructionRetired") { ins[k]++; ti[p]++ } else if (src == "TotalCycles") { cyc[k]++; tc[p]++ }
  seen[k] = 1
}
END {
  best = ""; for (p in ti) if (best == "" || ti[p] > ti[best]) best = p
  if (best == "") { print "no church-bv.exe samples"; exit 1 }
  printf "pid %s instr %d cycles %d ipc %.4f\n", best, ti[best], tc[best], ti[best] / tc[best]
  for (k in seen) { split(k, q, SUBSEP); if (q[1] == best) printf "%d\t%d\t%s\n", ins[k], cyc[k], q[2] | "sort -t'\t' -k1,1nr" }
}
