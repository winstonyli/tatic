#!/bin/bash
# l2 (2026-11-30): for a pmcprof trace (memmove.sh), the nearest four church-bv.exe frames of each sample whose leaf is
# in vcruntime140.dll (memory copies), per counter. The dump is streamed (with stacks it is ~10x the trace: 3.4 GB for
# 333 MB), never written; caller addresses are named once by llvm-symbolizer with inlined frames, so a `Vec::insert`
# inlined into `RuleTable::plus` shows as both. Usage: callers.sh <etl> <exe> > callers.txt
set -o pipefail
X="/c/Program Files (x86)/Windows Kits/10/Windows Performance Toolkit/xperf.exe"
etl="$1"; exe="$2"; tmp="${etl%.etl}.callers"
"$X" -tle -tti -i "$etl" -a dumper -provider {ce1dbfb4-137e-4da6-87b0-3f59aa102cbc} {b3e675d7-2554-4f18-830b-2762732560de} \
  {2cb15d1d-5fc1-11d2-abe1-00a0c911f518} {def2fe46-7bd6-4b80-bd94-f57fe20d0ce3} 2>/dev/null | awk -F, '
  function t(s) { gsub(/^ +| +$/, "", s); return s }
  t($1) == "ImageId" && $3 ~ /church-bv\.exe/ && $7 ~ /"church-bv\.exe"/ && !b { b = strtonum(t($4)) }
  t($1) == "PmcInterrupt" && $3 ~ /church-bv\.exe/ { src = t($8); tot[src]++
    if ($7 ~ /vcruntime140\.dll/) { want[t($2) " " t($4)] = src; vc[src]++ } }
  t($1) == "Stack" { k = t($2) " " t($3); if ((k in want) && d[k] < 4 && $6 ~ /church-bv\.exe/) {
    d[k]++; p[k] = p[k] (d[k] > 1 ? " " : "") sprintf("0x%x", strtonum(t($5)) - b + 0x140000000) } }
  END { for (s in tot) printf "# %s: %d samples, %d in vcruntime140\n", s, tot[s], vc[s]
        for (k in p) n[want[k] "\t" p[k]]++; for (x in n) print n[x] "\t" x }' > "$tmp.raw" || exit 1
for s in InstructionRetired TotalCycles; do
  printf '# %s: %d with a church-bv caller\n' "$s" "$(awk -F'\t' -v s="$s" '$2 == s { c += $1 } END { print c + 0 }' "$tmp.raw")"; done
grep "^#" "$tmp.raw"
grep -v '^#' "$tmp.raw" | cut -f3 | tr ' ' '\n' | sort -u > "$tmp.addrs"
# each address: its inlined frames, innermost first, joined by " < "; a sample's first four church-bv frames by " | "
llvm-symbolizer --obj="$exe" --inlines --functions=short < "$tmp.addrs" | awk -v RS= -v FS='\n' \
  '{ s = ""; for (i = 1; i <= NF; i += 2) s = s (s == "" ? "" : " < ") $i; print s }' | paste -d'\t' "$tmp.addrs" - > "$tmp.map" || exit 1
awk -F'\t' 'FNR == NR { m[$1] = $2; next } !/^#/ { q = split($3, a, " "); s = m[a[1]]; for (i = 2; i <= q; i++) s = s " | " m[a[i]]
  c[$2 "\t" s] += $1 } END { for (k in c) print c[k] "\t" k }' "$tmp.map" "$tmp.raw" | sort -t$'\t' -k2,2 -k1,1nr
rm -f "${tmp:?}.raw" "${tmp:?}.addrs" "${tmp:?}.map"
