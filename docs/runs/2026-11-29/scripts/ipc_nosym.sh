#!/bin/bash
# a1 (2026-11-29): ipc_tally.awk's table from a pmcprof trace with one church-bv.exe run, in seconds:
# xperf dumps only PerfInfo, KernelTraceControl and Image events, unsymbolized (no stack lines); each in-image program
# counter is named once by llvm-symbolizer against the exe's PDB, other modules keep `Image!Unknown`. 24 s + 11 s against
# 1860 s for the symbolized full dump, identical table (runs 2026-11-29-a1-dumpfilter2; 96 s end to end in
# 2026-11-29-a1-nosymtool). Usage: ipc_nosym.sh <etl> <exe>
set -o pipefail
X="/c/Program Files (x86)/Windows Kits/10/Windows Performance Toolkit/xperf.exe"
etl="$1"; exe="$2"; tmp="${etl%.etl}"; in="$tmp.exe.txt"
"$X" -tle -tti -i "$etl" -a dumper -provider {ce1dbfb4-137e-4da6-87b0-3f59aa102cbc} {b3e675d7-2554-4f18-830b-2762732560de} \
  {2cb15d1d-5fc1-11d2-abe1-00a0c911f518} 2>/dev/null | awk -F, '$3 ~ /church-bv\.exe/ && $1 ~ /PmcInterrupt|ImageId/' > "$in" || exit 1
base=$(awk -F, '$1 ~ /ImageId/ && $7 ~ /"church-bv\.exe"/ {gsub(/ /,"",$4); gsub(/ /,"",$5); print $4, $5; exit}' "$in")
[ -n "$base" ] || { echo "no ImageId line for church-bv.exe"; exit 1; }
read -r b sz <<< "$base"
# distinct in-image addresses, as PE virtual addresses (ImageBase 0x140000000 + RVA)
awk -F, -v b="$b" -v sz="$sz" 'function h(x) { return strtonum(x) } BEGIN { lo = h(b); hi = lo + h(sz) }
  $1 ~ /PmcInterrupt/ { pc = $5; gsub(/ /, "", pc); v = h(pc); if (v >= lo && v < hi) a[sprintf("0x%x", v - lo + 0x140000000)] = 1 }
  END { for (x in a) print x }' "$in" > "$tmp.addrs" || exit 1
# the PDB's function name as xperf prints it (short); a public symbol with no function record (memcpy, rustc shims)
# has none, and takes its linkage name, as xperf does
llvm-symbolizer --obj="$exe" --no-inlines --functions=short < "$tmp.addrs" | awk 'NR % 3 == 1' > "$tmp.names" || exit 1
llvm-symbolizer --obj="$exe" --no-inlines --functions=linkage --no-demangle < "$tmp.addrs" | awk 'NR % 3 == 1' > "$tmp.link" || exit 1
paste -d'\t' "$tmp.addrs" "$tmp.names" "$tmp.link" | awk -F'\t' -v OFS='\t' '{ print $1, ($2 == "" ? $3 : $2) }' > "$tmp.map"
awk -F'\t' -v b="$b" 'function h(x) { return strtonum(x) } FNR == NR { m[$1] = $2; next }
  { split($0, f, ","); n = length(f); src = f[n - 1]; gsub(/ /, "", src); pc = f[5]; gsub(/ /, "", pc)
    k = sprintf("0x%x", h(pc) - h(b) + 0x140000000)
    if (k in m) fn = "church-bv.exe!" m[k]; else { fn = f[7]; for (i = 8; i <= n - 2; i++) fn = fn "," f[i]; gsub(/^ +| +$/, "", fn) }
    if (src == "InstructionRetired") { ins[fn]++; ti++ } else if (src == "TotalCycles") { cyc[fn]++; tc++ }; seen[fn] = 1
    p = f[3]; sub(/.*\( */, "", p); sub(/ *\).*/, "", p) }
  END { printf "pid %s instr %d cycles %d ipc %.4f\n", p, ti, tc, ti / tc; for (k in seen) printf "%d\t%d\t%s\n", ins[k], cyc[k], k | "sort -t\"\t\" -k1,1nr" }' \
  "$tmp.map" <(awk -F, '$1 ~ /PmcInterrupt/' "$in") || exit 1
rm -f "${tmp:?}.exe.txt" "${tmp:?}.addrs" "${tmp:?}.names" "${tmp:?}.link" "${tmp:?}.map"
