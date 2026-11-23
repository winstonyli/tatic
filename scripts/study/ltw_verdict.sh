#!/bin/bash
# ltw_verdict.sh <gate run dir> <P run dir>: the lt-word stage-1 verdict over cells A and B (gate dir, s<salt>_A|B) and P
# (P dir, s<salt>_P), salts 1-3, by the pre-registered rule in docs/superpowers/specs/2026-11-19-lt-word-spike-design.md,
# "The A/B" and "What a no means". Exits 2 on REFUSED, else 0; ltw_verdict_check.sh tests it. One awk does the reading
# past the file checks (a process start costs up to a second on this machine).
g=$1; p=$2
[ -d "$g" ] && [ -d "$p" ] || { echo "usage: ltw_verdict.sh <gate run dir> <P run dir>" >&2; exit 2; }
refuse() { echo "verdict: REFUSED: $1"; exit 2; }
shopt -s nullglob
held=(); bands=(); logs=()
for s in 1 2 3; do
  for a in A B P; do
    if [ $a = P ]; then d=$p/s${s}_P; else d=$g/s${s}_$a; fi
    for f in failed held.txt held_lt_total.txt; do [ -s "$d/$f" ] || refuse "missing $d/$f"; done
    read -r x < "$d/failed"; [ "${x%$'\r'}" = 0 ] || refuse "cell $a salt $s failed"
    read -r c < "$d/held.txt"; read -r l < "$d/held_lt_total.txt"; held+=("${c%$'\r'}" "${l%$'\r'}")
    [ $a = B ] || { [ -s "$d/held_bands.txt" ] || refuse "missing $d/held_bands.txt"; bands+=("$d/held_bands.txt"); }
    [ $a = P ] && continue
    for l in 1 2 3; do
      m=("$d/cold_streams_streams_${l}_none"/mine_*.log); [ ${#m[@]} -gt 0 ] || refuse "no mine log in $d/cold_streams_streams_${l}_none"
      logs+=("${m[@]}")
    done
  done
done
awk -v held="${held[*]}" '
  # cuts are compared unrounded (ratio) and printed to 4 places (cut)
  function ratio(P, B) { return P == 0 ? "nan" : (P - B) / P }
  function cut(P, B) { return P == 0 ? "nan" : sprintf("%.4f", ratio(P, B)) }
  # a side with an `lt` below its root: with one leading `lt(` stripped, it still holds `lt(`
  function below(s, sep,   x, a, b) { split(s, x, sep); a = x[1]; b = x[2]; sub(/^lt\(/, "", a); sub(/^lt\(/, "", b); return a ~ /lt\(/ || b ~ /lt\(/ }
  { sub(/\r$/, ""); k = split(FILENAME, f, "/") }
  # the A-P control rows per (loop, band); A`s `none` rows (the table`s) are skipped
  f[k] == "held_bands.txt" { if ($1 ~ /^[123]$/) { key = substr(f[k-1], 2, 1) SUBSEP $1 SUBSEP $2; row[substr(f[k-1], 4, 1), key] = $3 " " $4 " " $5; keys[key] = 1 }; next }
  { c = f[k-2]; s = substr(c, 2, 1); side = substr(c, 4, 1); l = f[k-1]; sub(/^cold_streams_streams_/, "", l); sub(/_none$/, "", l) }
  /^RULEMINER straggler/ { t = $0; sub(/^RULEMINER straggler [^:]*: /, "", t); sub(/ \([0-9]+ machine proofs.*$/, "", t)
    if (below(t, " = ") && !seen[c, l, t]++) n[side, s, l]++ }
  /^RULEMINER chosen/ && side == "B" { t = $0; sub(/^RULEMINER chosen \([^)]*\): /, "", t)
    if (below(t, " -> ") && !seen[c, l, "chosen", t]++) ch[s, l] = ch[s, l] "chosen " s "/" l ": " t "\n" }
  END {
    for (key in keys) if (row["A", key] != row["P", key]) {
      split(key, q, SUBSEP); v = q[1] * 1e6 + q[2] * 1e3 + q[3]
      if (best == "" || v < bv) { best = q[1] "/" q[2] " " q[3]; bv = v }
    }
    if (best != "") { print "verdict: FINDING: A-P control " best; exit }
    split(held, h, " "); i = 0
    for (s = 1; s <= 3; s++) for (j = 1; j <= 3; j++) { a = substr("ABP", j, 1); C[a, s] = h[++i]; L[a, s] = h[++i] }
    for (s = 1; s <= 3; s++) {
      lc = cut(L["P", s], L["B", s]); print "salt " s ": held_lt cut " lc "; control P " C["P", s] " cut " cut(C["P", s], C["B", s])
      if (L["P", s] == 0 || ratio(L["P", s], L["B", s]) <= 0) { fail[s] = 1; nf++ }
      lA += L["A", s]; lP += L["P", s]; lB += L["B", s]; cP += C["P", s]; cB += C["B", s]
    }
    for (s = 1; s <= 3; s++) for (l = 1; l <= 3; l++) {
      print "stragglers " s "/" l ": A " n["A", s, l] + 0 " B " n["B", s, l] + 0
      if (n["B", s, l] + 0 < 20) short[s, l] = 1
    }
    for (s = 1; s <= 3; s++) for (l = 1; l <= 3; l++) printf "%s", ch[s, l]
    lc = cut(lP, lB); cc = cut(cP, cB)
    print "held_lt A " lA " P " lP " B " lB " cut " lc "; control cut " cc
    if (nf == 0 && cP > 0 && ratio(lP, lB) > ratio(cP, cB)) { print (ratio(lP, lB) >= 0.08 ? "verdict: YES" : "verdict: REAL BUT SMALL"); exit }
    # a NO is unanswered when every failing salt (all three when each cut was positive) has a short B loop
    if (nf == 0) for (s = 1; s <= 3; s++) fail[s] = 1
    for (s = 1; s <= 3; s++) if (fail[s]) {
      any = 0; for (l = 1; l <= 3; l++) if (short[s, l]) { any = 1; list = list (list == "" ? "" : " ") s "/" l }
      if (!any) { print "verdict: NO"; exit }
    }
    print "verdict: NO, UNANSWERED (" list ")"
  }' "${bands[@]}" "${logs[@]}"
