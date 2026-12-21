"""k probe edit 2 (temporary): appends tests k3_wat (WAT, records' callees and the cycle of K3_TERMS[K3_TERM]) after k_ed.py's block.
Usage: python -P k_ed2.py <tree> <file with the extra test body>"""
import sys
R = sys.argv[1]
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
NL = '\r\n' if '\r\n' in u else '\n'
with open(sys.argv[2], 'r', encoding='utf-8', newline='') as h: add = h.read()
assert add.count('fn k3_wat') == 1 and u.count('fn k3_wat') == 0
u += add.replace('\r\n', '\n').replace('\n', NL)
with open(q, 'w', encoding='utf-8', newline='') as h: h.write(u)
