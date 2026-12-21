"""g4 (temporary edit on top of b3_ed.py's `on` arm, reverted with git): arm `z1` turns e3's skip off, so the second
attempt is made after every decline as z1 made it; arm `skip` leaves the tree as it is.
Usage (as <scratch>/g4/ed.py, which g4_run.sh calls): python -P g4_ed.py <tree> skip|z1"""
import sys
p = sys.argv[1] + '/crates/tatic/src/jit/compile.rs'
with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
old = "    if matches!(why, Decline::Outside(w) if !matches!(w, Why::Kind)) {"
assert t.count(old) == 1
if sys.argv[2] == 'z1':
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t.replace(old, "    if false {"))
