"""v3, v4: variants of t4's 46 `Width` terms for the wrap-on arm, one `id<TAB>source` line each (id `<k>:<variant>`).
Variants: orig; eta (each short call of the entry's own name `(f a..)` becomes `(lam (w..) (f a.. w..))`); cut (it becomes
`(lam (w..) 0)`); etav (each bare use of the name becomes `(lam (w..) (f w..))`); lamv (it becomes `(lam (w..) 0)`);
all (eta and etav); same (the five terms with no short call only: the lambda in the other arm becomes the name).
Usage: python -P v3_variants.py <t4_causes.tsv> <out list>"""
import sys, csv

SAME = {80: '(lam (v11 v12) 0)', 108: '(lam (v15 v16) 0)', 186: '(lam (v13 v14) 4)', 188: '(lam (v14 v15) 5)', 257: '(lam (v24 v25) v1)'}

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

def show(t):
    return t if isinstance(t, str) else '(' + ' '.join(show(x) for x in t) + ')'

class Tx:
    def __init__(self, f, k, short, bare):
        self.f, self.k, self.short, self.bare, self.n, self.hits = f, k, short, bare, 900, 0
    def fresh(self, n):
        ws = ['w%d' % (self.n + i) for i in range(n)]; self.n += n; return ws
    def go(self, t, head=False):
        if isinstance(t, str):
            if t == self.f and not head and self.bare:
                self.hits += 1; ws = self.fresh(self.k)
                return ['lam', ws, [self.f] + ws if self.bare == 'eta' else '0']
            return t
        if not t: return t
        h = t[0]
        if h == self.f:
            args = [self.go(a) for a in t[1:]]
            if len(args) < self.k and self.short:
                self.hits += 1; ws = self.fresh(self.k - len(args))
                return ['lam', ws, [self.f] + args + ws if self.short == 'eta' else '0']
            return [h] + args
        if h == 'lam': return [h, t[1], self.go(t[2])]
        if h == 'rec': return [h, t[1], t[2], self.go(t[3])]
        if h == 'let': return [h, [t[1][0], self.go(t[1][1])], self.go(t[2])]
        return [self.go(h, head=isinstance(h, str))] + [self.go(a) for a in t[1:]]

rows = [r for r in csv.DictReader(open(sys.argv[1], encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE) if r['wrap_cause'] == 'Outside(Width)']
assert len(rows) == 46, len(rows)
out = []
for r in rows:
    k, src = int(r['k']), r['source']
    t = parse(src); assert t[0] == 'rec' and show(t) == src, k
    out.append(('%d:orig' % k, src)); seen = {src}
    for name, short, bare in (('eta', 'eta', None), ('cut', 'cut', None), ('etav', None, 'eta'), ('lamv', None, 'cut'), ('all', 'eta', 'eta')):
        tx = Tx(t[1], len(t[2]), short, bare)
        new = show([t[0], t[1], t[2], tx.go(t[3])])
        if tx.hits and new not in seen: seen.add(new); out.append(('%d:%s' % (k, name), new))
    if k in SAME:
        assert src.count(SAME[k]) == 1, k
        out.append(('%d:same' % k, src.replace(SAME[k], t[1])))
with open(sys.argv[2], 'w', encoding='utf-8', newline='\n') as f:
    for i, s in out: f.write(i + '\t' + s + '\n')
print(len(out), 'variants of', len(rows), 'terms')
