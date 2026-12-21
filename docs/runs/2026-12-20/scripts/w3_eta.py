"""w3: every short call of a `Rec` in the typed family's declined terms eta-expanded to a full call, as a list to rerun.
A short call is `(f a..)` inside `(rec f (p..) ..)`, or `((rec f (p..) ..) a..)`, with fewer arguments than parameters;
it becomes `(lam (w..) (HEAD a.. w..))`. Reads the probe's `W3<TAB>k<TAB>outcome<TAB>source` lines; writes
`k<TAB>source` for each declined term the rewrite changes, and prints how many terms of each cause it changes.
Usage: python -P w3_eta.py <family.txt> <out list>"""
import sys, io, collections
TAB = chr(9)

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
    def __init__(self): self.n, self.hits = 900, 0
    def eta(self, head, args, k):
        self.hits += 1
        ws = ['w%d' % (self.n + i) for i in range(k - len(args))]; self.n += len(ws)
        return ['lam', ws, [head] + args + ws]
    def go(self, t, recs):
        if isinstance(t, str) or not t: return t
        h = t[0]
        if h == 'lam': return [h, t[1], self.go(t[2], recs)]
        if h == 'rec': return [h, t[1], t[2], self.go(t[3], dict(recs, **{t[1]: len(t[2])}))]
        if h == 'let': return [h, [t[1][0], self.go(t[1][1], recs)], self.go(t[2], recs)]
        args = [self.go(a, recs) for a in t[1:]]
        if isinstance(h, str):
            if h in recs and len(args) < recs[h]: return self.eta(h, args, recs[h])
            return [h] + args
        head = self.go(h, recs)
        if h[0] == 'rec' and len(args) < len(h[2]): return self.eta(head, args, len(h[2]))
        return [head] + args

rows = [l.rstrip('\r\n').split(TAB) for l in io.open(sys.argv[1], encoding='utf-8', errors='replace') if l.startswith('W3' + TAB)]
tot, chg, out = collections.Counter(), collections.Counter(), []
for _, k, outcome, src in rows:
    tot[outcome] += 1
    if not outcome.startswith('declined'): continue
    t = parse(src); assert show(t) == src, k
    tx = Tx(); new = show(tx.go(t, {}))
    if tx.hits: chg[outcome] += 1; out.append(k + TAB + new)
with io.open(sys.argv[2], 'w', encoding='utf-8', newline='\n') as f:
    for l in out: f.write(l + '\n')
print('outcome\tterms\twith a short call')
for o in sorted(tot): print(o, tot[o], chg[o] if o.startswith('declined') else 'not asked', sep=TAB)
