"""k probe edit 3 (temporary): appends terms to K3_TERMS. Usage: python -P k_ed3.py <tree> <terms file, one per line>"""
import sys
R = sys.argv[1]
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
NL = '\r\n' if '\r\n' in u else '\n'
terms = [l.strip() for l in open(sys.argv[2], encoding='utf-8') if l.strip() and not l.startswith('#')]
anchor = '];' + NL + NL + '#[test]' + NL + '#[ignore = "probe k3"]' + NL + 'fn k3_compile'
assert u.count(anchor) == 1
add = ''.join('    "%s",%s' % (t.replace('\\', '\\\\').replace('"', '\\"'), NL) for t in terms)
u = u.replace(anchor, add + anchor)
with open(q, 'w', encoding='utf-8', newline='') as h: h.write(u)
