"""z1: the typed family's terms whose outcome moved between the w3 probe (before x1) and the z1 probe, each classed by
its row of w3_eta.tsv: whether the w3 rewrite put the new binder at the entry's result, and whether the short call's
arguments are all values (a variable, a literal, a lambda or a `Rec`, closed or not: wider than the βv policy).
Usage: python -P z1_tab.py <w3 family.txt> <z1 family.txt> <w3_eta.tsv> [out.tsv]"""
import sys, io, collections
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = 0
    def go():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t != '(': return t
        out = []
        while toks[pos] != ')': out.append(go())
        pos += 1; return out
    return go()
def rows(p, tag):
    d = {}
    for l in io.open(p, encoding='utf-8', errors='replace'):
        if l.startswith(tag + '\t'):
            _, k, out, src = l.rstrip('\r\n').split('\t')
            d[src] = (k, out)
    return d
old, new = rows(sys.argv[1], 'W3'), rows(sys.argv[2], 'Z1')
assert old.keys() == new.keys(), (len(old), len(new))
eta = {}
for l in list(io.open(sys.argv[3], encoding='utf-8'))[1:]:
    k, before, after, src, e = l.rstrip('\n').split('\t')
    eta[src] = (after, e)
def klass(src):
    if src not in eta: return 'no short literal or named call (not in w3 table)'
    after, e = eta[src]
    t = parse(e); body = t[2] if t[0] == 'lam' else t[3]
    if not (isinstance(body, list) and body[0] == 'lam' and body[1][0].startswith('w')): return 'short call inside the term'
    call = body[2]; n = len(body[1]); args = call[1:len(call) - n]
    val = all(isinstance(a, str) or a[0] in ('lam', 'rec') for a in args)
    return 'entry result, ' + ('args are values' if val else 'an argument is a call or an if')
c = collections.Counter(); out = []
for src, (k, o) in old.items():
    n = new[src][1]
    if o != n:
        c[(o, n, klass(src))] += 1; out.append((int(k), o, n, klass(src), src))
for key, n in sorted(c.items()): print(*key, n, sep='\t')
print('moved', len(out), 'of', len(old))
# the w3 table's entry-result value rows that did not move
stay = collections.Counter(new[s][1] for s in eta if klass(s) == 'entry result, args are values' and old[s][1] == new[s][1])
print('entry result with value args, unmoved:', dict(stay))
if len(sys.argv) > 4:
    with io.open(sys.argv[4], 'w', encoding='utf-8', newline='\n') as f:
        f.write('k\tbefore\tafter\tclass\tsource\n')
        for r in sorted(out): f.write('\t'.join(map(str, r)) + '\n')
