"""u4: how each of t4's 268 entry terms uses its own name (short, full, over-applied call; bare value), by wrap outcome."""
import sys, csv, collections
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
def uses(t, f, k, acc, head=False):
    if isinstance(t, str):
        if t == f and not head: acc['bare'] += 1
        return
    if not t: return
    h = t[0]
    if h == f:
        n = len(t) - 1
        acc['short' if n < k else 'full' if n == k else 'over'] += 1
        for a in t[1:]: uses(a, f, k, acc)
    elif h in ('lam',): uses(t[2], f, k, acc)
    elif h == 'rec': uses(t[3], f, k, acc)
    elif h == 'let': uses(t[1][1], f, k, acc); uses(t[2], f, k, acc)
    else:
        uses(h, f, k, acc, head=isinstance(h, str))
        for a in t[1:]: uses(a, f, k, acc)
rows = list(csv.DictReader(open(sys.argv[1], encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE))
tab = collections.Counter(); ex = {}
for r in rows:
    t = parse(r['source']); assert t[0] == 'rec'
    acc = collections.Counter(); uses(t[3], t[1], len(t[2]), acc)
    out = r['wrap_cause'] or r['new_outcome'].split(':')[0]
    key = (out, 'short' if acc['short'] else '-', 'over' if acc['over'] else '-', 'bare' if acc['bare'] else '-')
    tab[key] += 1; ex.setdefault(key, r['k'])
print('outcome\tshort\tover\tbare\tterms\tfirst_k')
for k in sorted(tab): print('\t'.join(k), tab[k], ex[k], sep='\t')
