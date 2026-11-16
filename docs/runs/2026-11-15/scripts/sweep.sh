#!/usr/bin/env bash
# v0.12 verdict sweep. `sweep.sh run <label>` applies patches/v012-sweep.patch (TATIC_SWEEP prints one
# `sweep<TAB>thread<TAB>hash<TAB>kind<TAB>installed<TAB>dispatch<TAB>msg` line per `prove_install` call to stderr;
# an unnamed `big` thread has an empty thread field, so it is keyed by its Hash alone), runs
# `cargo test -j 10 -p tatic --lib jit::tests:: -- proof::tests::baseline:: --nocapture --test-threads=10`
# (`--nocapture` or libtest swallows passing tests' stderr; the second filter adds the baseline and census terms
# `jit::tests::` misses), keeps the `sweep` lines `sort -u` in $RUN_DIR/sweep-<label>.tsv and copies them to
# %LOCALAPPDATA%\claude-runs\tatic\v012-sweep\<label>.tsv; the patch is reverted in a trap. Exit 2 without RUN_DIR
# (launch it as `run.ps1 -Kind probe -Name v012-sweep-<label> -Affinity CFF -Command "bash <this> run <label>"`),
# with no `sweep` line, or when `base-aa` has not the line count `run base` recorded in base.count (`wc -l` of the sorted
# file; later labels may differ, reported). `sweep.sh diff <a> <b>` compares the two stable files by (thread, hash),
# prints `CLASS|MSG|ONLY-A|ONLY-B key: before -> after` per difference (MSG: only the message moved) and exits 1 on any.
# Applies with `git apply` and reverts with `git apply -R`, so it works on a dirty tree.
set -u
here=$(cd "$(dirname "$0")" && pwd)
patch="$here/../patches/v012-sweep.patch"
stable=$(cygpath -u "$LOCALAPPDATA")/claude-runs/tatic/v012-sweep

case "${1:-}" in
run)
  label=${2:?label}
  [ -n "${RUN_DIR:-}" ] || { echo "sweep.sh: RUN_DIR not set (launch through run.ps1)" >&2; exit 2; }
  run_dir=$(cygpath -u "$RUN_DIR")
  out="$run_dir/sweep-$label.tsv"
  cd "$here/../../../.." || exit 2
  git apply "$patch" || { echo "sweep.sh: patch does not apply" >&2; exit 2; }
  trap 'git apply -R "$patch"' EXIT
  TATIC_SWEEP=1 cargo test -j 10 -p tatic --lib jit::tests:: -- proof::tests::baseline:: --nocapture --test-threads=10 \
    > "$run_dir/sweep-$label.raw" 2>&1
  echo "cargo test exit $?" >&2
  tr -d '\r' < "$run_dir/sweep-$label.raw" | grep -a '^sweep	' | sort -u > "$out"
  n=$(wc -l < "$out" | tr -d ' ')
  [ "$n" -gt 0 ] || { echo "sweep.sh: no sweep line (see $run_dir/sweep-$label.raw)" >&2; exit 2; }
  mkdir -p "$stable"
  cp "$out" "$stable/$label.tsv"
  echo "sweep $label: $n lines"
  if [ "$label" = base ]; then
    echo "$n" > "$stable/base.count"
  elif [ "$label" = base-aa ]; then
    want=$(cat "$stable/base.count" 2>/dev/null)
    [ "$n" = "$want" ] || { echo "sweep.sh: base-aa has $n lines, base had ${want:-none}" >&2; exit 2; }
  else
    echo "base had $(cat "$stable/base.count" 2>/dev/null) lines; this has $n"
  fi
  echo "sweep $label: $n lines" > "$run_dir/headline.txt"
  ;;
diff)
  a=${2:?a}; b=${3:?b}
  awk -F'\t' -v OFS='\t' '
    function val(  s) { s = $4 OFS $5 OFS $6; return s }
    FNR == NR { k = $2 OFS $3; v = val(); A[k] = (k in A && A[k] != v) ? A[k] " | " v : v; M[k] = $7; next }
    { k = $2 OFS $3; v = val(); B[k] = (k in B && B[k] != v) ? B[k] " | " v : v; N[k] = $7 }
    END {
      bad = 0
      for (k in A) {
        kk = k; gsub(OFS, " ", kk)
        if (!(k in B)) { print "ONLY-A " kk ": " A[k] " -> (absent)"; bad = 1 }
        else if (A[k] != B[k]) { print "CLASS " kk ": " A[k] " -> " B[k]; bad = 1 }
        else if (M[k] != N[k]) { print "MSG " kk ": " M[k] " -> " N[k]; bad = 1 }
      }
      for (k in B) if (!(k in A)) { kk = k; gsub(OFS, " ", kk); print "ONLY-B " kk ": (absent) -> " B[k]; bad = 1 }
      exit bad
    }' "$stable/$a.tsv" "$stable/$b.tsv" | sort
  exit "${PIPESTATUS[0]}"
  ;;
*) echo "usage: sweep.sh run <label> | diff <a> <b>" >&2; exit 2 ;;
esac
