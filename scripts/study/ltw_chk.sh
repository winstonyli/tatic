# ltw_chk.sh, sourced by ltw_sample.sh and ltw_followup.sh (which set `here` to this directory): the held check of a law
# file, one exe run each and no other process (a process start costs about a quarter second here).
# ltw_init <out dir>: once, before any chk; every law file chk is given lies under <out dir>, whose Windows form is
# computed here once, so a law file's is built with string edits.
ltw_init() {
  . "$here/../gate/arm_env.sh"
  unset CHECK_FAST # each check sets its own; an inherited one would turn the full checks fast
  mapfile -t env_tmpl < <(held_env @RULES@ @LAW@)
  out=$1; mkdir -p "$out"; wout=$(cygpath -w "$out")
}
# said <log>: sets P and FR from its CHECKED line (proved, and free: no whole-term machine proof); `-` when it has none
said() {
  local line; P=-; FR=-
  while IFS= read -r line; do
    [[ ${line%$'\r'} =~ ^CHECKED\ ([0-9]+)\ .*\(([0-9]+)\ with ]] && { P=${BASH_REMATCH[1]}; FR=${BASH_REMATCH[2]}; return; }
  done < "$1"
}
# chk <rules (Windows)> <law file> <log> [full]: $exe's held check (full: without CHECK_FAST); sets X (exit), P and FR
chk() {
  local x ee=() w=${2#"$out"}
  w=$wout${w//\//\\}
  for x in "${env_tmpl[@]}"; do
    [ "$4" = full ] && [ "$x" = CHECK_FAST=1 ] && continue
    x=${x/@RULES@/$1}; ee+=("${x/@LAW@/$w}")
  done
  local -x "${ee[@]}"
  "$exe" rule-set-kernel-check < /dev/null > "$3" 2>&1; X=$?
  said "$3"
}
