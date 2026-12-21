"""k probe edit 4 (temporary): appends the test file given (one `fn <name>`) to the typed family's test file.
Usage: python -P k_ed4.py <tree> <test file> <fn name>"""
import sys
R, f, name = sys.argv[1:4]
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
NL = '\r\n' if '\r\n' in u else '\n'
with open(f, 'r', encoding='utf-8', newline='') as h: add = h.read()
assert add.count('fn ' + name) == 1 and u.count('fn ' + name) == 0
u += add.replace('\r\n', '\n').replace('\n', NL)
with open(q, 'w', encoding='utf-8', newline='') as h: h.write(u)
